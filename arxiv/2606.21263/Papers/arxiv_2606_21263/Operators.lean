module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry M. Polyakov, "Spectral asymptotics
   for two-term even-order differential operators with homogeneous delay", arXiv:2606.21263v1,
   https://arxiv.org/abs/2606.21263. Original paper copyright (c) 2026 Dmitry M. Polyakov,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_21263.SobolevChain

/-!
# Differential, Delay, and Perturbation Operators for `arxiv-2606.21263`

This module defines the operators, domains, sesquilinear form, and Fourier matrix coefficients
from Section 2 and Section 5 of Dmitry M. Polyakov, *"Spectral asymptotics for two-term even-order
differential operators with homogeneous delay"* (`arXiv:2606.21263v1`):

* The operator domain `unperturbedOpDomain`, the unperturbed self-adjoint differential operator
  `unperturbedOp` ($\mathcal{A} y = (-1)^k y^{(2k)}$), the form domain `formDomain`
  ($\mathfrak{D}(\mathfrak{h}^\alpha)$), and the $k$-th derivative energy map `formDerivMap`.
* The homogeneous delay contraction operator `delayContraction`
  ($(\mathcal{L}(\alpha) y)(x) = y(\alpha x)$ for $\alpha \in (0, 1)$), the potential bound
  `SatisfiesPotentialBound` ($\|V\|_{L^\infty(0, 1)} \le c_0\sqrt{\alpha}$, Eq. `(2.2)`),
  the perturbation operator `perturbationOp` ($\mathcal{B}(\alpha) = -V \mathcal{L}(\alpha)$),
  its operator norm bound $\|\mathcal{B}(\alpha)\|_{B(L^2(0, 1))} \le c_0$,
  the nonlocal operator `nonlocalDelayOp` ($\mathcal{H}(\alpha) = \mathcal{A} -
  \mathcal{B}(\alpha)$),
  and the sesquilinear form `delaySesquilinearForm` ($\mathfrak{h}^\alpha$).
* The perturbation matrix coefficients `bCoeffDirichlet` ($b_{pj}^D$),
  `bCoeffNeumann` ($b_{pj}^N$), `bCoeffMode`, and the Section 2 example potential
  `examplePotential` ($V(x) = e^{ix}\sqrt{\alpha}/20$, $c_0 = 1/20 < 1/8$).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_21263

open MeasureTheory Set Filter Complex intervalIntegral
open scoped Real ENNReal NNReal InnerProductSpace ComplexConjugate LinearPMap Topology

/-! ### Section 1: Unperturbed Operator $\mathcal{A}$ and Form Domain -/

private lemma unique_of_forall_inner_modeEigenLp_eq (bc : BoundaryType)
    {w₁ w₂ : L2UnitInterval}
    (h : ∀ m : ℕ, ⟪modeEigenLp bc m, w₁⟫_ℂ = ⟪modeEigenLp bc m, w₂⟫_ℂ) : w₁ = w₂ := by
  refine (eigenHilbertBasis bc).repr.injective ?_
  ext m
  rw [eigenHilbertBasis_repr_apply, eigenHilbertBasis_repr_apply, h m]

/-- The domain $\mathfrak{D}(\mathcal{A})$ of the unperturbed self-adjoint even-order differential
operator $\mathcal{A} y = (-1)^k y^{(2k)}$ with boundary condition `bc`. -/
def unperturbedOpDomain (bc : BoundaryType) (k : ℕ) : Submodule ℂ L2UnitInterval where
  carrier := {u : L2UnitInterval | ∃ w : L2UnitInterval,
    ∀ m : ℕ, ⟪modeEigenLp bc m, w⟫_ℂ = (modeEigenvalue bc k m : ℂ) * ⟪modeEigenLp bc m, u⟫_ℂ}
  zero_mem' := ⟨0, fun m ↦ by simp⟩
  add_mem' := by
    rintro u₁ u₂ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
    refine ⟨w₁ + w₂, fun m ↦ ?_⟩
    rw [inner_add_right, inner_add_right, hw₁ m, hw₂ m, mul_add]
  smul_mem' := by
    rintro c u ⟨w, hw⟩
    refine ⟨c • w, fun m ↦ ?_⟩
    rw [inner_smul_right, inner_smul_right, hw m, mul_left_comm]

theorem mem_unperturbedOpDomain_iff (bc : BoundaryType) (k : ℕ) (u : L2UnitInterval) :
    u ∈ unperturbedOpDomain bc k ↔
      ∃ w : L2UnitInterval, ∀ m : ℕ,
        ⟪modeEigenLp bc m, w⟫_ℂ = (modeEigenvalue bc k m : ℂ) * ⟪modeEigenLp bc m, u⟫_ℂ := by rfl

/-- The action of the unperturbed operator $\mathcal{A}$ on its domain. -/
def unperturbedOpLinearMap (bc : BoundaryType) (k : ℕ) :
    unperturbedOpDomain bc k →ₗ[ℂ] L2UnitInterval where
  toFun u := Classical.choose u.2
  map_add' u₁ u₂ := by
    refine unique_of_forall_inner_modeEigenLp_eq bc fun m ↦ ?_
    have h1 := Classical.choose_spec u₁.2 m
    have h2 := Classical.choose_spec u₂.2 m
    have h12 := Classical.choose_spec (u₁ + u₂).2 m
    rw [h12, inner_add_right, h1, h2]
    change (modeEigenvalue bc k m : ℂ) * ⟪modeEigenLp bc m, (u₁ : L2UnitInterval) + u₂⟫_ℂ = _
    rw [inner_add_right, mul_add]
  map_smul' c u := by
    refine unique_of_forall_inner_modeEigenLp_eq bc fun m ↦ ?_
    have h1 := Classical.choose_spec u.2 m
    have hc := Classical.choose_spec (c • u).2 m
    rw [hc, RingHom.id_apply, inner_smul_right, h1]
    change (modeEigenvalue bc k m : ℂ) * ⟪modeEigenLp bc m, c • (u : L2UnitInterval)⟫_ℂ = _
    rw [inner_smul_right, mul_left_comm]

/-- The unperturbed self-adjoint operator $\mathcal{A} : \mathfrak{D}(\mathcal{A}) \subset L^2(0, 1)
\to L^2(0, 1)$ of order $2k$ with boundary condition `bc` (Section 2, lines 133–141). -/
def unperturbedOp (bc : BoundaryType) (k : ℕ) : L2UnitInterval →ₗ.[ℂ] L2UnitInterval :=
  ⟨unperturbedOpDomain bc k, unperturbedOpLinearMap bc k⟩

theorem unperturbedOp_domain (bc : BoundaryType) (k : ℕ) :
    (unperturbedOp bc k).domain = unperturbedOpDomain bc k := by rfl

theorem inner_modeEigenLp_unperturbedOp (bc : BoundaryType) (k : ℕ)
    (u : (unperturbedOp bc k).domain) (m : ℕ) :
    ⟪modeEigenLp bc m, unperturbedOp bc k u⟫_ℂ =
      (modeEigenvalue bc k m : ℂ) * ⟪modeEigenLp bc m, (u : L2UnitInterval)⟫_ℂ :=
  Classical.choose_spec u.2 m

theorem unperturbedOp_eq_iff (bc : BoundaryType) (k : ℕ)
    (u : (unperturbedOp bc k).domain) (w : L2UnitInterval) :
    unperturbedOp bc k u = w ↔
      ∀ m : ℕ, ⟪modeEigenLp bc m, w⟫_ℂ =
        (modeEigenvalue bc k m : ℂ) * ⟪modeEigenLp bc m, (u : L2UnitInterval)⟫_ℂ := by
  constructor
  · rintro rfl m; exact inner_modeEigenLp_unperturbedOp bc k u m
  · intro hw
    exact unique_of_forall_inner_modeEigenLp_eq bc fun m ↦
      (inner_modeEigenLp_unperturbedOp bc k u m).trans (hw m).symm

/-- Each basis eigenfunction $e_m$ belongs to $\mathfrak{D}(\mathcal{A})$. -/
theorem modeEigenLp_mem_unperturbedOpDomain (bc : BoundaryType) (k m : ℕ) :
    modeEigenLp bc m ∈ unperturbedOpDomain bc k := by
  rw [mem_unperturbedOpDomain_iff]
  refine ⟨(modeEigenvalue bc k m : ℂ) • modeEigenLp bc m, fun n ↦ ?_⟩
  rw [inner_smul_right]
  by_cases hnm : n = m
  · subst hnm; rfl
  · rw [inner_modeEigenLp_of_ne bc hnm, mul_zero, mul_zero]

/-- The unperturbed operator $\mathcal{A}$ acts on $e_m$ by $\mathcal{A} e_m = \mu_m e_m$. -/
theorem unperturbedOp_modeEigenLp (bc : BoundaryType) (k m : ℕ) :
    unperturbedOp bc k ⟨modeEigenLp bc m,
      (unperturbedOp_domain bc k).symm ▸ modeEigenLp_mem_unperturbedOpDomain bc k m⟩ =
      (modeEigenvalue bc k m : ℂ) • modeEigenLp bc m := by
  rw [unperturbedOp_eq_iff]
  intro n
  rw [inner_smul_right]
  by_cases hnm : n = m
  · subst hnm; rfl
  · rw [inner_modeEigenLp_of_ne bc hnm, mul_zero, mul_zero]

/-- Symmetry of the unperturbed operator $\mathcal{A}$:
$\langle \mathcal{A} u, v \rangle_{L^2(0, 1)} = \langle u, \mathcal{A} v \rangle_{L^2(0, 1)}$ for
all $u, v \in \mathfrak{D}(\mathcal{A})$. -/
theorem isSymmetric_unperturbedOp (bc : BoundaryType) (k : ℕ)
    (u v : (unperturbedOp bc k).domain) :
    ⟪unperturbedOp bc k u, (v : L2UnitInterval)⟫_ℂ =
      ⟪(u : L2UnitInterval), unperturbedOp bc k v⟫_ℂ := by
  let b := eigenHilbertBasis bc
  rw [← b.repr.inner_map_map, ← b.repr.inner_map_map, lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun m ↦ ?_
  rw [RCLike.inner_apply, RCLike.inner_apply,
    eigenHilbertBasis_repr_apply, eigenHilbertBasis_repr_apply,
    eigenHilbertBasis_repr_apply, eigenHilbertBasis_repr_apply,
    inner_modeEigenLp_unperturbedOp, inner_modeEigenLp_unperturbedOp,
    map_mul, Complex.conj_ofReal]
  ring

/-- The operator domain $\mathfrak{D}(\mathcal{A})$ is dense in $L^2(0, 1)$. -/
theorem dense_domain_unperturbedOp (bc : BoundaryType) (k : ℕ) :
    Dense ((unperturbedOp bc k).domain : Set L2UnitInterval) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff,
    ← (eigenHilbertBasis bc).dense_span]
  refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨m, rfl⟩
  rw [eigenHilbertBasis_apply, unperturbedOp_domain]
  exact modeEigenLp_mem_unperturbedOpDomain bc k m

/-- The unperturbed operator $\mathcal{A}$ is self-adjoint: $\mathcal{A}^\dagger = \mathcal{A}$
(Section 2, line 133). -/
theorem isSelfAdjoint_unperturbedOp (bc : BoundaryType) (k : ℕ) :
    IsSelfAdjoint (unperturbedOp bc k) := by
  rw [LinearPMap.isSelfAdjoint_def]
  have hdense : Dense ((unperturbedOp bc k).domain : Set L2UnitInterval) :=
    dense_domain_unperturbedOp bc k
  refine le_antisymm ?_ (LinearPMap.IsFormalAdjoint.le_adjoint hdense
    (fun u v ↦ isSymmetric_unperturbedOp bc k u v))
  have hdom : (unperturbedOp bc k)†.domain ≤ (unperturbedOp bc k).domain := by
    intro u hu
    let u' : (unperturbedOp bc k)†.domain := ⟨u, hu⟩
    rw [unperturbedOp_domain, mem_unperturbedOpDomain_iff]
    refine ⟨(unperturbedOp bc k)† u', fun m ↦ ?_⟩
    have hfad := LinearPMap.adjoint_isFormalAdjoint hdense u'
      ⟨modeEigenLp bc m, (unperturbedOp_domain bc k).symm ▸
        modeEigenLp_mem_unperturbedOpDomain bc k m⟩
    rw [unperturbedOp_modeEigenLp bc k m, inner_smul_right] at hfad
    have hconj := congrArg (starRingEnd ℂ) hfad
    rw [inner_conj_symm, map_mul, Complex.conj_ofReal, inner_conj_symm] at hconj
    exact hconj
  refine ⟨hdom, fun x y hxy ↦ ?_⟩
  have hxy' : (x : L2UnitInterval) = (y : L2UnitInterval) := hxy
  rw [eq_comm, unperturbedOp_eq_iff]
  intro m
  have hfad := LinearPMap.adjoint_isFormalAdjoint hdense x
    ⟨modeEigenLp bc m, (unperturbedOp_domain bc k).symm ▸
      modeEigenLp_mem_unperturbedOpDomain bc k m⟩
  rw [unperturbedOp_modeEigenLp bc k m, inner_smul_right] at hfad
  have hconj := congrArg (starRingEnd ℂ) hfad
  rw [inner_conj_symm, map_mul, Complex.conj_ofReal, inner_conj_symm, hxy'] at hconj
  exact hconj

/-- The unperturbed operator $\mathcal{A}$ is closed. -/
theorem isClosed_unperturbedOp (bc : BoundaryType) (k : ℕ) :
    (unperturbedOp bc k).IsClosed := by
  rw [← LinearPMap.isSelfAdjoint_def.mp (isSelfAdjoint_unperturbedOp bc k)]
  exact LinearPMap.adjoint_isClosed (dense_domain_unperturbedOp bc k)

/-- The form domain $\mathfrak{D}(\mathfrak{h}^\alpha) \subset W_2^k(0, 1)$ of the sesquilinear form
$\mathfrak{h}^\alpha$ (Section 2, line 185). -/
def formDomain (bc : BoundaryType) (k : ℕ) : Submodule ℂ L2UnitInterval where
  carrier := {u : L2UnitInterval | ∃ w : L2UnitInterval,
    ∀ m : ℕ, ⟪modeEigenLp bc m, w⟫_ℂ =
      ((Real.pi * (modeNatIndex bc m : ℝ)) ^ k : ℂ) * ⟪modeEigenLp bc m, u⟫_ℂ}
  zero_mem' := ⟨0, fun m ↦ by simp⟩
  add_mem' := by
    rintro u₁ u₂ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
    refine ⟨w₁ + w₂, fun m ↦ ?_⟩
    rw [inner_add_right, inner_add_right, hw₁ m, hw₂ m, mul_add]
  smul_mem' := by
    rintro c u ⟨w, hw⟩
    refine ⟨c • w, fun m ↦ ?_⟩
    rw [inner_smul_right, inner_smul_right, hw m, mul_left_comm]

theorem mem_formDomain_iff (bc : BoundaryType) (k : ℕ) (u : L2UnitInterval) :
    u ∈ formDomain bc k ↔
      ∃ w : L2UnitInterval, ∀ m : ℕ, ⟪modeEigenLp bc m, w⟫_ℂ =
        ((Real.pi * (modeNatIndex bc m : ℝ)) ^ k : ℂ) * ⟪modeEigenLp bc m, u⟫_ℂ := by rfl

/-- The $k$-th order spectral derivative map on $\mathfrak{D}(\mathfrak{h}^\alpha)$ representing
$u \mapsto u^{(k)}$ in the form pairing $(u^{(k)}, v^{(k)})_{L^2(0, 1)}$. -/
def formDerivMap (bc : BoundaryType) (k : ℕ) : formDomain bc k →ₗ[ℂ] L2UnitInterval where
  toFun u := Classical.choose u.2
  map_add' u₁ u₂ := by
    refine unique_of_forall_inner_modeEigenLp_eq bc fun m ↦ ?_
    have h1 := Classical.choose_spec u₁.2 m
    have h2 := Classical.choose_spec u₂.2 m
    have h12 := Classical.choose_spec (u₁ + u₂).2 m
    rw [h12, inner_add_right, h1, h2]
    change ((Real.pi * (modeNatIndex bc m : ℝ)) ^ k : ℂ) *
      ⟪modeEigenLp bc m, (u₁ : L2UnitInterval) + u₂⟫_ℂ = _
    rw [inner_add_right, mul_add]
  map_smul' c u := by
    refine unique_of_forall_inner_modeEigenLp_eq bc fun m ↦ ?_
    have h1 := Classical.choose_spec u.2 m
    have hc := Classical.choose_spec (c • u).2 m
    rw [hc, RingHom.id_apply, inner_smul_right, h1]
    change ((Real.pi * (modeNatIndex bc m : ℝ)) ^ k : ℂ) *
      ⟪modeEigenLp bc m, c • (u : L2UnitInterval)⟫_ℂ = _
    rw [inner_smul_right, mul_left_comm]

theorem inner_modeEigenLp_formDerivMap (bc : BoundaryType) (k : ℕ)
    (u : formDomain bc k) (m : ℕ) :
    ⟪modeEigenLp bc m, formDerivMap bc k u⟫_ℂ =
      ((Real.pi * (modeNatIndex bc m : ℝ)) ^ k : ℂ) *
        ⟪modeEigenLp bc m, (u : L2UnitInterval)⟫_ℂ :=
  Classical.choose_spec u.2 m

/-- The Sobolev $W_2^k(0, 1)$ norm squared $\|u\|_{W_2^k(0, 1)}^2 = \|u\|_{L^2(0, 1)}^2 +
\|u^{(k)}\|_{L^2(0, 1)}^2$ on $\mathfrak{D}(\mathfrak{h}^\alpha)$. -/
def formSobolevNormSq (bc : BoundaryType) (k : ℕ) (u : formDomain bc k) : ℝ :=
  ‖(u : L2UnitInterval)‖ ^ 2 + ‖formDerivMap bc k u‖ ^ 2

theorem formSobolevNormSq_def (bc : BoundaryType) (k : ℕ) (u : formDomain bc k) :
    formSobolevNormSq bc k u = ‖(u : L2UnitInterval)‖ ^ 2 + ‖formDerivMap bc k u‖ ^ 2 := by rfl

/-! ### Section 2: Delay Contraction, Perturbation, and Nonlocal Operator -/

private lemma map_mul_left_unitIntervalMeasure_le {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    unitIntervalMeasure.map (fun x : ℝ ↦ α * x) ≤
      ENNReal.ofReal (α⁻¹) • unitIntervalMeasure := by
  have hα_pos : 0 < α := hα.1
  have hα_lt : α < 1 := hα.2
  have hmeas : Measurable (fun x : ℝ ↦ α * x) := measurable_const_mul α
  rw [Measure.le_iff]
  intro s hs
  rw [Measure.map_apply hmeas hs, smul_apply, smul_eq_mul, unitIntervalMeasure_def,
    Measure.restrict_apply (hmeas hs), Measure.restrict_apply hs]
  have hsub : (fun x : ℝ ↦ α * x) ⁻¹' s ∩ Set.Ioo 0 1 ⊆
      (fun x : ℝ ↦ α * x) ⁻¹' (s ∩ Set.Ioo 0 1) := by
    rintro x ⟨hxs, hx0, hx1⟩
    refine ⟨hxs, mul_pos hα_pos hx0, ?_⟩
    nlinarith
  calc volume ((fun x : ℝ ↦ α * x) ⁻¹' s ∩ Set.Ioo 0 1)
      ≤ volume ((fun x : ℝ ↦ α * x) ⁻¹' (s ∩ Set.Ioo 0 1)) := measure_mono hsub
    _ = (volume.map (fun x : ℝ ↦ α * x)) (s ∩ Set.Ioo 0 1) :=
        (Measure.map_apply hmeas (hs.inter measurableSet_Ioo)).symm
    _ = ENNReal.ofReal |α⁻¹| * volume (s ∩ Set.Ioo 0 1) := by
        rw [Real.map_volume_mul_left hα_pos.ne', smul_apply, smul_eq_mul]
    _ = ENNReal.ofReal α⁻¹ * volume (s ∩ Set.Ioo 0 1) := by
        rw [abs_of_pos (inv_pos.mpr hα_pos)]

private lemma memLp_comp_delay {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {f : ℝ → ℂ}
    (hf : MemLp f 2 unitIntervalMeasure) :
    MemLp (fun x : ℝ ↦ f (α * x)) 2 unitIntervalMeasure := by
  have hmeas : Measurable (fun x : ℝ ↦ α * x) := measurable_const_mul α
  have hmap := map_mul_left_unitIntervalMeasure_le hα
  calc eLpNorm (f ∘ fun x : ℝ ↦ α * x) 2 unitIntervalMeasure
      ≤ ENNReal.ofReal α⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm f 2 unitIntervalMeasure :=
        MeasureTheory.eLpNorm_comp_le_of_map_le_smul hmeas.aemeasurable hmap 2
    _ < ⊤ := ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top)
        hf.eLpNorm_lt_top

private lemma eLpNorm_comp_delay_le {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {f : ℝ → ℂ}
    (hf : MemLp f 2 unitIntervalMeasure) :
    eLpNorm (fun x : ℝ ↦ f (α * x)) 2 unitIntervalMeasure ≤
      ENNReal.ofReal (1 / Real.sqrt α) * eLpNorm f 2 unitIntervalMeasure := by
  have _ := hf
  have hmeas : Measurable (fun x : ℝ ↦ α * x) := measurable_const_mul α
  have hmap := map_mul_left_unitIntervalMeasure_le hα
  have hle := MeasureTheory.eLpNorm_comp_le_of_map_le_smul (g := f) hmeas.aemeasurable hmap 2
  have hpow : ENNReal.ofReal α⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal =
      ENNReal.ofReal (1 / Real.sqrt α) := by
    have hto : (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
    rw [hto, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hα.1),
      ← Real.sqrt_eq_rpow, Real.sqrt_inv, one_div]
  rwa [hpow] at hle

/-- Raw linear map on $L^2(0, 1)$ sending $y$ to $x \mapsto y(\alpha x)$ for $\alpha \in (0, 1)$
(and $0$ outside $\alpha \in (0, 1)$). -/
private def delayContractionLinear (α : ℝ) : L2UnitInterval →ₗ[ℂ] L2UnitInterval where
  toFun y :=
    if hα : α ∈ Set.Ioo (0 : ℝ) 1 then
      (memLp_comp_delay hα (Lp.memLp y)).toLp (fun x ↦ (y : ℝ → ℂ) (α * x))
    else 0
  map_add' y₁ y₂ := by
    by_cases hα : α ∈ Set.Ioo (0 : ℝ) 1
    · simp only [hα, ↓reduceDIte]
      have hmeas : Measurable (fun x : ℝ ↦ α * x) := measurable_const_mul α
      have hmap := map_mul_left_unitIntervalMeasure_le hα
      have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ α * x)
          unitIntervalMeasure unitIntervalMeasure :=
        ⟨hmeas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s _ h0 ↦ by
          have hle := hmap s
          rw [smul_apply, smul_eq_mul, h0, mul_zero, nonpos_iff_eq_zero] at hle
          exact hle⟩
      refine Lp.ext ?_
      filter_upwards [(memLp_comp_delay hα (Lp.memLp (y₁ + y₂))).coeFn_toLp,
        Lp.coeFn_add ((memLp_comp_delay hα (Lp.memLp y₁)).toLp _)
          ((memLp_comp_delay hα (Lp.memLp y₂)).toLp _),
        (memLp_comp_delay hα (Lp.memLp y₁)).coeFn_toLp,
        (memLp_comp_delay hα (Lp.memLp y₂)).coeFn_toLp,
        hqmp.ae (Lp.coeFn_add y₁ y₂)] with x h12 hadd h1 h2 hcomp
      rw [h12, hadd, Pi.add_apply, h1, h2, hcomp, Pi.add_apply]
    · simp [hα]
  map_smul' c y := by
    by_cases hα : α ∈ Set.Ioo (0 : ℝ) 1
    · simp only [hα, ↓reduceDIte, RingHom.id_apply]
      have hmeas : Measurable (fun x : ℝ ↦ α * x) := measurable_const_mul α
      have hmap := map_mul_left_unitIntervalMeasure_le hα
      have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ α * x)
          unitIntervalMeasure unitIntervalMeasure :=
        ⟨hmeas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s _ h0 ↦ by
          have hle := hmap s
          rw [smul_apply, smul_eq_mul, h0, mul_zero, nonpos_iff_eq_zero] at hle
          exact hle⟩
      refine Lp.ext ?_
      filter_upwards [(memLp_comp_delay hα (Lp.memLp (c • y))).coeFn_toLp,
        Lp.coeFn_smul c ((memLp_comp_delay hα (Lp.memLp y)).toLp _),
        (memLp_comp_delay hα (Lp.memLp y)).coeFn_toLp,
        hqmp.ae (Lp.coeFn_smul c y)] with x hcy hsmul hy hcomp
      rw [hcy, hsmul, Pi.smul_apply, hy, hcomp, Pi.smul_apply]
    · simp [hα]

private lemma norm_delayContractionLinear_le (α : ℝ) (y : L2UnitInterval) :
    ‖delayContractionLinear α y‖ ≤
      (if α ∈ Set.Ioo (0 : ℝ) 1 then 1 / Real.sqrt α else 0) * ‖y‖ := by
  by_cases hα : α ∈ Set.Ioo (0 : ℝ) 1
  · simp only [delayContractionLinear, LinearMap.coe_mk, AddHom.coe_mk, hα, ↓reduceDIte,
      ↓reduceIte]
    rw [Lp.norm_toLp, Lp.norm_def]
    have hle := eLpNorm_comp_delay_le hα (Lp.memLp y)
    have hne : eLpNorm (y : ℝ → ℂ) 2 unitIntervalMeasure ≠ ⊤ := (Lp.memLp y).eLpNorm_ne_top
    have hpos : 0 ≤ 1 / Real.sqrt α := by positivity
    calc (eLpNorm (fun x ↦ (y : ℝ → ℂ) (α * x)) 2 unitIntervalMeasure).toReal
        ≤ (ENNReal.ofReal (1 / Real.sqrt α) *
            eLpNorm (y : ℝ → ℂ) 2 unitIntervalMeasure).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne) hle
      _ = 1 / Real.sqrt α * (eLpNorm (y : ℝ → ℂ) 2 unitIntervalMeasure).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos]
  · simp [delayContractionLinear, hα]

/-- The homogeneous delay contraction operator $\mathcal{L}(\alpha) : L^2(0, 1) \to L^2(0, 1)$,
$(\mathcal{L}(\alpha) y)(x) = y(\alpha x)$ for $\alpha \in (0, 1)$ (Section 2, lines 142–146). -/
def delayContraction (α : ℝ) : L2UnitInterval →L[ℂ] L2UnitInterval :=
  LinearMap.mkContinuous (delayContractionLinear α)
    (if α ∈ Set.Ioo (0 : ℝ) 1 then 1 / Real.sqrt α else 0)
    (norm_delayContractionLinear_le α)

theorem coeFn_delayContraction {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (y : L2UnitInterval) :
    ⇑(delayContraction α y) =ᵐ[unitIntervalMeasure] fun x ↦ (y : ℝ → ℂ) (α * x) := by
  change ⇑(delayContractionLinear α y) =ᵐ[unitIntervalMeasure] _
  simp only [delayContractionLinear, LinearMap.coe_mk, AddHom.coe_mk, hα, ↓reduceDIte]
  exact (memLp_comp_delay hα (Lp.memLp y)).coeFn_toLp

theorem norm_delayContraction_le {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ‖delayContraction α‖ ≤ 1 / Real.sqrt α := by
  classical
  have h := LinearMap.mkContinuous_norm_le (delayContractionLinear α)
    (by positivity : 0 ≤ if α ∈ Set.Ioo (0 : ℝ) 1 then 1 / Real.sqrt α else 0)
    (norm_delayContractionLinear_le α)
  simpa [delayContraction, hα] using h

theorem norm_delayContraction_apply_le {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (y : L2UnitInterval) :
    ‖delayContraction α y‖ ≤ ‖y‖ / Real.sqrt α := by
  have h := (ContinuousLinearMap.le_opNorm (delayContraction α) y).trans
    (mul_le_mul_of_nonneg_right (norm_delayContraction_le hα) (norm_nonneg y))
  rwa [one_div_mul_eq_div] at h

/-- The $L^\infty(0, 1)$ norm $\|V\|_{L^\infty(0, 1)}$ of a potential
$V : \mathbb{R} \to \mathbb{C}$. -/
def potentialEssSupNorm (V : ℝ → ℂ) : ℝ :=
  (MeasureTheory.eLpNorm V ∞ unitIntervalMeasure).toReal

theorem potentialEssSupNorm_def (V : ℝ → ℂ) :
    potentialEssSupNorm V = (MeasureTheory.eLpNorm V ∞ unitIntervalMeasure).toReal := by rfl

/-- The potential bound hypothesis $V \in L^\infty(0, 1)$ and
$\|V\|_{L^\infty(0, 1)} \le c_0 \sqrt{\alpha}$ (Equation `(2.2)`). -/
def SatisfiesPotentialBound (V : ℝ → ℂ) (α c₀ : ℝ) : Prop :=
  MeasureTheory.MemLp V ∞ unitIntervalMeasure ∧
    potentialEssSupNorm V ≤ c₀ * Real.sqrt α

theorem satisfiesPotentialBound_def (V : ℝ → ℂ) (α c₀ : ℝ) :
    SatisfiesPotentialBound V α c₀ ↔
      MeasureTheory.MemLp V ∞ unitIntervalMeasure ∧
        potentialEssSupNorm V ≤ c₀ * Real.sqrt α := by rfl

@[simp] theorem satisfiesPotentialBound_iff (V : ℝ → ℂ) (α c₀ : ℝ) :
    SatisfiesPotentialBound V α c₀ ↔
      MeasureTheory.MemLp V ∞ unitIntervalMeasure ∧
        potentialEssSupNorm V ≤ c₀ * Real.sqrt α := by rfl

private lemma memLp_neg_mul_of_memLp_top {V : ℝ → ℂ}
    (hV : MemLp V ∞ unitIntervalMeasure) (g : L2UnitInterval) :
    MemLp (fun x ↦ -(V x * (g : ℝ → ℂ) x)) 2 unitIntervalMeasure :=
  (hV.mul (Lp.memLp g)).neg

private lemma eLpNorm_neg_mul_le_of_memLp_top {V : ℝ → ℂ}
    (hV : MemLp V ∞ unitIntervalMeasure) (g : L2UnitInterval) :
    eLpNorm (fun x ↦ -(V x * (g : ℝ → ℂ) x)) 2 unitIntervalMeasure ≤
      eLpNorm V ∞ unitIntervalMeasure * eLpNorm (g : ℝ → ℂ) 2 unitIntervalMeasure := by
  have _ := hV
  have hneg : (fun x ↦ -(V x * (g : ℝ → ℂ) x)) = -(V • (g : ℝ → ℂ)) := by rfl
  rw [hneg, eLpNorm_neg]
  exact MeasureTheory.eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos 2 (by norm_num)

private def mulNegPotentialLinear (V : ℝ → ℂ) : L2UnitInterval →ₗ[ℂ] L2UnitInterval where
  toFun g := by
    classical
    exact if hV : MemLp V ∞ unitIntervalMeasure then
      (memLp_neg_mul_of_memLp_top hV g).toLp (fun x ↦ -(V x * (g : ℝ → ℂ) x))
    else 0
  map_add' g₁ g₂ := by
    classical
    by_cases hV : MemLp V ∞ unitIntervalMeasure
    · simp only [hV, ↓reduceDIte]
      refine Lp.ext ?_
      filter_upwards [(memLp_neg_mul_of_memLp_top hV (g₁ + g₂)).coeFn_toLp,
        Lp.coeFn_add ((memLp_neg_mul_of_memLp_top hV g₁).toLp _)
          ((memLp_neg_mul_of_memLp_top hV g₂).toLp _),
        (memLp_neg_mul_of_memLp_top hV g₁).coeFn_toLp,
        (memLp_neg_mul_of_memLp_top hV g₂).coeFn_toLp,
        Lp.coeFn_add g₁ g₂] with x h12 hadd h1 h2 hg
      rw [h12, hadd, Pi.add_apply, h1, h2, hg, Pi.add_apply]
      ring
    · simp [hV]
  map_smul' c g := by
    classical
    by_cases hV : MemLp V ∞ unitIntervalMeasure
    · simp only [hV, ↓reduceDIte, RingHom.id_apply]
      refine Lp.ext ?_
      filter_upwards [(memLp_neg_mul_of_memLp_top hV (c • g)).coeFn_toLp,
        Lp.coeFn_smul c ((memLp_neg_mul_of_memLp_top hV g).toLp _),
        (memLp_neg_mul_of_memLp_top hV g).coeFn_toLp,
        Lp.coeFn_smul c g] with x hcg hsmul hg hcs
      rw [hcg, hsmul, Pi.smul_apply, hg, hcs, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    · simp [hV]

private lemma norm_mulNegPotentialLinear_le (V : ℝ → ℂ) (g : L2UnitInterval) :
    ‖mulNegPotentialLinear V g‖ ≤ potentialEssSupNorm V * ‖g‖ := by
  classical
  by_cases hV : MemLp V ∞ unitIntervalMeasure
  · simp only [mulNegPotentialLinear, LinearMap.coe_mk, AddHom.coe_mk, hV, ↓reduceDIte]
    rw [Lp.norm_toLp, Lp.norm_def, potentialEssSupNorm_def]
    have hle := eLpNorm_neg_mul_le_of_memLp_top hV g
    rw [← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hV.eLpNorm_ne_top (Lp.memLp g).eLpNorm_ne_top) hle
  · simp only [mulNegPotentialLinear, LinearMap.coe_mk, AddHom.coe_mk, hV, ↓reduceDIte, norm_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (norm_nonneg g)

/-- Multiplication operator $g \mapsto -V g$ on $L^2(0, 1)$ for $V \in L^\infty(0, 1)$. -/
def mulNegPotentialOp (V : ℝ → ℂ) : L2UnitInterval →L[ℂ] L2UnitInterval :=
  LinearMap.mkContinuous (mulNegPotentialLinear V) (potentialEssSupNorm V)
    (norm_mulNegPotentialLinear_le V)

theorem coeFn_mulNegPotentialOp {V : ℝ → ℂ} (hV : MemLp V ∞ unitIntervalMeasure)
    (g : L2UnitInterval) :
    ⇑(mulNegPotentialOp V g) =ᵐ[unitIntervalMeasure] fun x ↦ -(V x * (g : ℝ → ℂ) x) := by
  classical
  change ⇑(mulNegPotentialLinear V g) =ᵐ[unitIntervalMeasure] _
  simp only [mulNegPotentialLinear, LinearMap.coe_mk, AddHom.coe_mk, hV, ↓reduceDIte]
  exact (memLp_neg_mul_of_memLp_top hV g).coeFn_toLp

theorem norm_mulNegPotentialOp_le (V : ℝ → ℂ) :
    ‖mulNegPotentialOp V‖ ≤ potentialEssSupNorm V :=
  LinearMap.mkContinuous_norm_le (mulNegPotentialLinear V) ENNReal.toReal_nonneg
    (norm_mulNegPotentialLinear_le V)

/-- The perturbation operator
$\mathcal{B}(\alpha) = -V \mathcal{L}(\alpha) : L^2(0, 1) \to L^2(0, 1)$
(Equation `(2.1)`, lines 150–152). -/
def perturbationOp (V : ℝ → ℂ) (α : ℝ) : L2UnitInterval →L[ℂ] L2UnitInterval :=
  (mulNegPotentialOp V).comp (delayContraction α)

theorem perturbationOp_def (V : ℝ → ℂ) (α : ℝ) :
    perturbationOp V α = (mulNegPotentialOp V).comp (delayContraction α) := by rfl

@[simp] theorem perturbationOp_apply (V : ℝ → ℂ) (α : ℝ) (y : L2UnitInterval) :
    perturbationOp V α y = mulNegPotentialOp V (delayContraction α y) := by rfl

theorem coeFn_perturbationOp {V : ℝ → ℂ} {α : ℝ}
    (hV : MemLp V ∞ unitIntervalMeasure) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (y : L2UnitInterval) :
    ⇑(perturbationOp V α y) =ᵐ[unitIntervalMeasure]
      fun x ↦ -(V x * (y : ℝ → ℂ) (α * x)) := by
  filter_upwards [coeFn_mulNegPotentialOp hV (delayContraction α y),
    coeFn_delayContraction hα y] with x hx1 hx2
  rw [perturbationOp_apply, hx1, hx2]

/-- Equation `(5.6)` (lines 684–692): under the potential condition
$\|V\|_{L^\infty(0, 1)} \le c_0 \sqrt{\alpha}$, the perturbation operator $\mathcal{B}(\alpha)$
is bounded on $L^2(0, 1)$ with $\|\mathcal{B}(\alpha)\|_{B(L^2(0, 1))} \le c_0$. -/
theorem norm_perturbationOp_le {V : ℝ → ℂ} {α c₀ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hV : SatisfiesPotentialBound V α c₀) :
    ‖perturbationOp V α‖ ≤ c₀ := by
  have hsqrt : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα.1
  calc ‖perturbationOp V α‖
      ≤ ‖mulNegPotentialOp V‖ * ‖delayContraction α‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ potentialEssSupNorm V * (1 / Real.sqrt α) :=
        mul_le_mul (norm_mulNegPotentialOp_le V) (norm_delayContraction_le hα)
          (norm_nonneg _) ENNReal.toReal_nonneg
    _ ≤ (c₀ * Real.sqrt α) * (1 / Real.sqrt α) :=
        mul_le_mul_of_nonneg_right hV.2 (by positivity)
    _ = c₀ := by field_simp [hsqrt.ne']

theorem norm_perturbationOp_apply_le {V : ℝ → ℂ} {α c₀ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hV : SatisfiesPotentialBound V α c₀) (y : L2UnitInterval) :
    ‖perturbationOp V α y‖ ≤ c₀ * ‖y‖ :=
  (ContinuousLinearMap.le_opNorm (perturbationOp V α) y).trans
    (mul_le_mul_of_nonneg_right (norm_perturbationOp_le hα hV) (norm_nonneg y))

/-- The nonlocal differential operator with homogeneous delay
$\mathcal{H}(\alpha) = \mathcal{A} - \mathcal{B}(\alpha)$ on the domain
$\mathfrak{D}(\mathcal{H}(\alpha)) = \mathfrak{D}(\mathcal{A})$ (Section 2, lines 163–170). -/
def nonlocalDelayOp (bc : BoundaryType) (k : ℕ) (V : ℝ → ℂ) (α : ℝ) :
    L2UnitInterval →ₗ.[ℂ] L2UnitInterval :=
  (-(perturbationOp V α : L2UnitInterval →ₗ[ℂ] L2UnitInterval)) +ᵥ unperturbedOp bc k

theorem nonlocalDelayOp_domain (bc : BoundaryType) (k : ℕ) (V : ℝ → ℂ) (α : ℝ) :
    (nonlocalDelayOp bc k V α).domain = unperturbedOpDomain bc k := by rfl

theorem nonlocalDelayOp_apply (bc : BoundaryType) (k : ℕ) (V : ℝ → ℂ) (α : ℝ)
    (u : (nonlocalDelayOp bc k V α).domain) :
    nonlocalDelayOp bc k V α u =
      unperturbedOp bc k ⟨(u : L2UnitInterval), by
        rw [unperturbedOp_domain, ← nonlocalDelayOp_domain bc k V α]
        exact u.2⟩ -
        perturbationOp V α (u : L2UnitInterval) := by
  change -(perturbationOp V α (u : L2UnitInterval)) +
    unperturbedOp bc k ⟨(u : L2UnitInterval), _⟩ = _
  abel

/-- The sesquilinear form $\mathfrak{h}^\alpha(u, v) = (u^{(k)}, v^{(k)})_{L^2(0, 1)} +
(V \mathcal{L}(\alpha) u, v)_{L^2(0, 1)}$ on $\mathfrak{D}(\mathfrak{h}^\alpha)$
(Equation `(2.3)`, lines 181–185). Note that in Mathlib's convention where
`⟪v, u⟫_ℂ` is linear in `u` and conjugate-linear in `v`, $(w_1, w_2)_{L^2(0, 1)}$ is
`⟪w₂, w₁⟫_ℂ` and $V \mathcal{L}(\alpha) u = -\mathcal{B}(\alpha) u$. -/
def delaySesquilinearForm (bc : BoundaryType) (k : ℕ) (V : ℝ → ℂ) (α : ℝ)
    (u v : formDomain bc k) : ℂ :=
  ⟪formDerivMap bc k v, formDerivMap bc k u⟫_ℂ -
    ⟪(v : L2UnitInterval), perturbationOp V α (u : L2UnitInterval)⟫_ℂ

theorem delaySesquilinearForm_def (bc : BoundaryType) (k : ℕ) (V : ℝ → ℂ) (α : ℝ)
    (u v : formDomain bc k) :
    delaySesquilinearForm bc k V α u v =
      ⟪formDerivMap bc k v, formDerivMap bc k u⟫_ℂ -
        ⟪(v : L2UnitInterval), perturbationOp V α (u : L2UnitInterval)⟫_ℂ := by rfl

/-! ### Section 3: Perturbation Matrix Coefficients $b_{pj}^D$, $b_{pj}^N$ and Section 2 Example -/

/-- The Dirichlet perturbation matrix coefficients
$b_{pj}^D = -2 \int_0^1 V(x) \sin(\pi j \alpha x) \sin(\pi p x)\,dx$
(Equation `(2.5)`, line 212). -/
def bCoeffDirichlet (V : ℝ → ℂ) (α : ℝ) (p j : ℕ) : ℂ :=
  -2 * ∫ x in (0 : ℝ)..1,
    V x * ((Real.sin (Real.pi * (j : ℝ) * α * x) *
      Real.sin (Real.pi * (p : ℝ) * x) : ℝ) : ℂ)

theorem bCoeffDirichlet_def (V : ℝ → ℂ) (α : ℝ) (p j : ℕ) :
    bCoeffDirichlet V α p j =
      -2 * ∫ x in (0 : ℝ)..1,
        V x * ((Real.sin (Real.pi * (j : ℝ) * α * x) *
          Real.sin (Real.pi * (p : ℝ) * x) : ℝ) : ℂ) := by rfl

/-- The Neumann perturbation matrix coefficients as printed in Equation `(2.7)`
(line 222): $b_{pj}^N = -2 \int_0^1 V(x) \cos(\pi j \alpha x) \cos(\pi p x)\,dx$. -/
def bCoeffNeumann (V : ℝ → ℂ) (α : ℝ) (p j : ℕ) : ℂ :=
  -2 * ∫ x in (0 : ℝ)..1,
    V x * ((Real.cos (Real.pi * (j : ℝ) * α * x) *
      Real.cos (Real.pi * (p : ℝ) * x) : ℝ) : ℂ)

theorem bCoeffNeumann_def (V : ℝ → ℂ) (α : ℝ) (p j : ℕ) :
    bCoeffNeumann V α p j =
      -2 * ∫ x in (0 : ℝ)..1,
        V x * ((Real.cos (Real.pi * (j : ℝ) * α * x) *
          Real.cos (Real.pi * (p : ℝ) * x) : ℝ) : ℂ) := by rfl

/-- The exact inner-product matrix entry
$b_{mj}^{\mathrm{mode}} = (\mathcal{B}(\alpha) e_j, e_m)_{L^2(0, 1)} =
\langle e_m, \mathcal{B}(\alpha) e_j \rangle_{\mathbb{C}}$ in the orthonormal basis $\{e_m\}$. -/
def bCoeffMode (bc : BoundaryType) (V : ℝ → ℂ) (α : ℝ) (m j : ℕ) : ℂ :=
  ⟪modeEigenLp bc m, perturbationOp V α (modeEigenLp bc j)⟫_ℂ

theorem bCoeffMode_def (bc : BoundaryType) (V : ℝ → ℂ) (α : ℝ) (m j : ℕ) :
    bCoeffMode bc V α m j =
      ⟪modeEigenLp bc m, perturbationOp V α (modeEigenLp bc j)⟫_ℂ := by rfl

/-- The concrete potential $V(x) = e^{ix}\sqrt{\alpha}/20$ from the Section 2 example
(lines 279–286, where $k = 2$ and $c_0 = 1/20 < 1/8$). -/
def examplePotential (α : ℝ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (x : ℂ)) * ((Real.sqrt α : ℝ) : ℂ) / 20

theorem examplePotential_def (α : ℝ) (x : ℝ) :
    examplePotential α x =
      Complex.exp (Complex.I * (x : ℂ)) * ((Real.sqrt α : ℝ) : ℂ) / 20 := by rfl

theorem satisfiesPotentialBound_examplePotential {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    SatisfiesPotentialBound (examplePotential α) α (1 / 20) := by
  have hcont : Continuous (examplePotential α) := by
    unfold examplePotential
    fun_prop
  have hbdd : ∀ x : ℝ, ‖examplePotential α x‖ ≤ (1 / 20 : ℝ) * Real.sqrt α := fun x ↦ by
    rw [examplePotential_def, norm_div, norm_mul,
      show Complex.I * (x : ℂ) = (x : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.mpr hα.1), Complex.norm_ofNat]
    linarith
  have hmem : MemLp (examplePotential α) ∞ unitIntervalMeasure :=
    MemLp.of_bound hcont.aestronglyMeasurable ((1 / 20 : ℝ) * Real.sqrt α)
      (Eventually.of_forall hbdd)
  refine ⟨hmem, ?_⟩
  rw [potentialEssSupNorm_def]
  have hle : eLpNorm (examplePotential α) ∞ unitIntervalMeasure ≤
      ENNReal.ofReal ((1 / 20 : ℝ) * Real.sqrt α) := by
    rw [eLpNorm_exponent_top hcont.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall hbdd)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans
    (ENNReal.toReal_ofReal (by positivity)).le

end Papers.arxiv_2606_21263
