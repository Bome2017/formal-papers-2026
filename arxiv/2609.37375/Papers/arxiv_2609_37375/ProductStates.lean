module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lesniewski, "Consistent histories
   and the ultrametric on infinite tensor products", arXiv:2609.37375 (v1),
   https://arxiv.org/abs/2609.37375. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import PaperLib.Analysis.CStarAlgebra.PureState
public import TauCeti.Analysis.CStarAlgebra.GNS.Uniqueness
public import TauCeti.Analysis.CStarAlgebra.State.Space
public import Papers.arxiv_2609_37375.SectorIrreducibility

/-!
# Induced Product States, Phase-Shift Invariance, and Pure-State GNS Realization

This module constructs the induced product state $\omega_R$ of a unit-vector sequence $R$ on the
quasi-local $C^*$-algebra `quasiLocalAlgebra H`, proves finite-register tensor factorization on
local operator products, proves exact invariance of $\omega_R$ under per-register phase shifts
$R \mapsto R^\theta$, establishes canonical unitary equivalence between the GNS representation of
`productFunctional R` and `sectorRep R`, and deduces via Segal's criterion that `productState R`
is a pure state for Section 4.1 (`\label{subsec:KvN}`, Theorem 4.2 `\label{thm:KvN}`) of Andrew
Lesniewski, *"Consistent histories and the ultrametric on infinite tensor products of Hilbert
spaces"* (`arXiv:2609.37375v1`), under standard Lean axioms.

## Main declarations

* `finsetLocalProd`, `finsetLocalProd_empty`, `finsetLocalProd_singleton`: finite-support products
  $\prod_{m \in s} (F_m)_{(m)}$ of single-register operators.
* `productFunctional`, `productFunctional_apply`, `productFunctional_apply_one`,
  `productFunctional_localRegisterOp`, `productFunctional_finsetLocalProd`,
  `productFunctional_phaseShift`: positive linear functional $\omega_R$, tensor factorization, and
  phase-shift invariance.
* `productState`, `productState_phaseShift`, `productState_mem_stateSpace`,
  `productFunctional_gnsEquiv`, `productFunctional_gnsEquiv_intertwines`,
  `productFunctional_gnsEquiv_gnsVector`, `productState_pure`: product state in
  `TauCeti.stateSpace (quasiLocalAlgebra H)`, canonical GNS unitary equivalence, and pure-state
  theorem.

## Source correspondence

* Section 4.1, Theorem 4.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_37375

open Filter Set
open scoped Real NNReal ENNReal ComplexOrder ComplexInnerProductSpace BigOperators Topology
open scoped TensorProduct lp

universe u

section ProductStates

section PureLocalProduct

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem localRegisterOp_pairwise_commute (s : Finset ℕ) (F : ℕ → H →L[ℂ] H) :
    (s : Set ℕ).Pairwise fun m n =>
      Commute (localRegisterOp m (F m)) (localRegisterOp n (F n)) :=
  fun _ _ _ _ hne => localRegisterOp_commute hne _ _

/-- Finite-support product $\prod_{m \in s} (F_m)_{(m)}$ of single-register operators in
$\mathfrak{A}$. -/
noncomputable def finsetLocalProd (s : Finset ℕ) (F : ℕ → H →L[ℂ] H) :
    InfiniteTensorSpace H →L[ℂ] InfiniteTensorSpace H :=
  s.noncommProd (fun m => localRegisterOp m (F m)) (localRegisterOp_pairwise_commute s F)

@[simp] theorem finsetLocalProd_empty (F : ℕ → H →L[ℂ] H) :
    finsetLocalProd (H := H) ∅ F = 1 :=
  Finset.noncommProd_empty _ _

@[simp] theorem finsetLocalProd_singleton (m : ℕ) (F : ℕ → H →L[ℂ] H) :
    finsetLocalProd (H := H) {m} F = localRegisterOp m (F m) :=
  Finset.noncommProd_singleton m _

private theorem finsetLocalProd_subset {s t : Finset ℕ} (hst : s ⊆ t) (F : ℕ → H →L[ℂ] H) :
    finsetLocalProd (H := H) t (fun m => if m ∈ s then F m else 1) = finsetLocalProd s F := by
  let G : ℕ → H →L[ℂ] H := fun m => if m ∈ s then F m else 1
  have hdisj : Disjoint (t \ s) s := disjoint_sdiff_self_left
  have hunion : (t \ s) ∪ s = t := Finset.sdiff_union_of_subset hst
  unfold finsetLocalProd
  have hcongr :
      t.noncommProd (fun m => localRegisterOp m (G m)) (localRegisterOp_pairwise_commute t G) =
        ((t \ s) ∪ s).noncommProd (fun m => localRegisterOp m (G m))
          (localRegisterOp_pairwise_commute ((t \ s) ∪ s) G) :=
    Finset.noncommProd_congr hunion.symm (fun _ _ => rfl) _
  rw [hcongr, Finset.noncommProd_union_of_disjoint hdisj]
  have hid : (t \ s).noncommProd (fun m => localRegisterOp m (G m))
      (localRegisterOp_pairwise_commute (t \ s) G) = 1 := by
    rw [Finset.noncommProd_eq_pow_card _ _ _
      (1 : InfiniteTensorSpace H →L[ℂ] InfiniteTensorSpace H)
      fun m hm => by simp [G, (Finset.mem_sdiff.mp hm).2, localRegisterOp_one], one_pow]
  rw [hid, one_mul]
  exact Finset.noncommProd_congr rfl (fun m hm => by simp [G, hm]) _

private theorem finsetLocalProd_mul (s₁ s₂ : Finset ℕ) (F₁ F₂ : ℕ → H →L[ℂ] H) :
    finsetLocalProd (H := H) s₁ F₁ * finsetLocalProd s₂ F₂ =
      finsetLocalProd (s₁ ∪ s₂)
        (fun m => (if m ∈ s₁ then F₁ m else 1) * (if m ∈ s₂ then F₂ m else 1)) := by
  have h1 : finsetLocalProd (H := H) s₁ F₁ =
      finsetLocalProd (s₁ ∪ s₂) (fun m => if m ∈ s₁ then F₁ m else 1) :=
    (finsetLocalProd_subset Finset.subset_union_left F₁).symm
  have h2 : finsetLocalProd (H := H) s₂ F₂ =
      finsetLocalProd (s₁ ∪ s₂) (fun m => if m ∈ s₂ then F₂ m else 1) :=
    (finsetLocalProd_subset Finset.subset_union_right F₂).symm
  rw [h1, h2]
  unfold finsetLocalProd
  rw [← Finset.noncommProd_mul_distrib (fun m => localRegisterOp m (if m ∈ s₁ then F₁ m else 1))
    (fun m => localRegisterOp m (if m ∈ s₂ then F₂ m else 1))
    (localRegisterOp_pairwise_commute _ _) (localRegisterOp_pairwise_commute _ _)
    (fun _ _ _ _ hne => localRegisterOp_commute hne _ _)]
  exact Finset.noncommProd_congr rfl (fun m _ => by rw [Pi.mul_apply, ← localRegisterOp_mul]) _

private noncomputable def unitizeOrFallback (v u : H) : H := by
  classical
  exact if v = 0 then u else (‖v‖⁻¹ : ℂ) • v

private noncomputable def unitizeScale (v : H) : ℂ := by
  classical
  exact if v = 0 then 0 else (‖v‖ : ℂ)

private theorem norm_unitizeOrFallback {v u : H} (hu : ‖u‖ = 1) : ‖unitizeOrFallback v u‖ = 1 := by
  classical
  unfold unitizeOrFallback
  split_ifs with hv
  · exact hu
  · have hpos : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v),
      inv_mul_cancel₀ hpos]

private theorem eq_unitizeScale_smul (v u : H) :
    v = unitizeScale v • unitizeOrFallback v u := by
  classical
  unfold unitizeScale unitizeOrFallback
  split_ifs with hv
  · simp [hv]
  · have hc : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul]

private noncomputable def appliedRecordSeq (R : RecordSeq H) (s : Finset ℕ) (F : ℕ → H →L[ℂ] H) :
    RecordSeq H where
  vec m := if m ∈ s then unitizeOrFallback (F m (R.vec m)) (R.vec m) else R.vec m
  norm_vec m := by
    split_ifs
    · exact norm_unitizeOrFallback (R.norm_vec m)
    · exact R.norm_vec m

private theorem recordSeq_eq {R₁ R₂ : RecordSeq H} (h : R₁.vec = R₂.vec) : R₁ = R₂ := by
  cases R₁; cases R₂; dsimp at h; subst h; rfl

private theorem finsetLocalProd_infiniteProductVec (R : RecordSeq H) (s : Finset ℕ)
    (F : ℕ → H →L[ℂ] H) :
    finsetLocalProd s F (infiniteProductVec R) =
      (∏ m ∈ s, unitizeScale (F m (R.vec m))) •
        infiniteProductVec (appliedRecordSeq R s F) := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [finsetLocalProd_empty, show (1 : InfiniteTensorSpace H →L[ℂ] InfiniteTensorSpace H)
      (infiniteProductVec R) = infiniteProductVec R from rfl, Finset.prod_empty, one_smul]
    exact congrArg infiniteProductVec (recordSeq_eq (funext fun k => by simp [appliedRecordSeq]))
  | cons m s hm ih =>
    unfold finsetLocalProd at ih ⊢
    rw [Finset.noncommProd_cons, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
      map_smul, Finset.prod_cons]
    have hm_vec : (appliedRecordSeq R s F).vec m = R.vec m := by simp [appliedRecordSeq, hm]
    have hB : F m ((appliedRecordSeq R s F).vec m) =
        unitizeScale (F m (R.vec m)) • unitizeOrFallback (F m (R.vec m)) (R.vec m) := by
      rw [hm_vec]; exact eq_unitizeScale_smul _ _
    rw [localRegisterOp_infiniteProductVec_of_eq_smul _ m (F m)
      (norm_unitizeOrFallback (R.norm_vec m)) hB, smul_smul, mul_comm _ (unitizeScale _)]
    have hseq : updateRecordSeq (appliedRecordSeq R s F) m
        (unitizeOrFallback (F m (R.vec m)) (R.vec m)) (norm_unitizeOrFallback (R.norm_vec m)) =
        appliedRecordSeq R (Finset.cons m s hm) F := by
      refine recordSeq_eq (funext fun k => ?_)
      simp only [updateRecordSeq_vec, appliedRecordSeq]
      by_cases hkm : k = m <;> simp [hkm]
    rw [hseq]

private theorem inner_infiniteProductVec_finsetLocalProd (R : RecordSeq H) (s : Finset ℕ)
    (F : ℕ → H →L[ℂ] H) :
    ⟪infiniteProductVec R, finsetLocalProd s F (infiniteProductVec R)⟫ =
      ∏ m ∈ s, ⟪R.vec m, F m (R.vec m)⟫ := by
  rw [finsetLocalProd_infiniteProductVec, inner_smul_right]
  let R' := appliedRecordSeq R s F
  have hstrong : StrongEquiv R R' := by
    rw [strongEquiv_iff]
    refine summable_of_ne_finset_zero (s := s) fun m hm => ?_
    have hvec : R'.vec m = R.vec m := by simp [R', appliedRecordSeq, hm]
    rw [hvec, inner_self_eq_norm_sq_to_K, R.norm_vec m]; simp
  let N₀ := s.sup id + 1
  have hev : (fun N => ∏ m ∈ Finset.range N, ⟪R.vec m, R'.vec m⟫) =ᶠ[atTop]
      fun _ => ∏ m ∈ s, ⟪R.vec m, R'.vec m⟫ := by
    filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
    have hsub : s ⊆ Finset.range N := fun m hm =>
      Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id) hm) hN)
    rw [← Finset.prod_sdiff hsub]
    have h1 : ∏ m ∈ Finset.range N \ s, ⟪R.vec m, R'.vec m⟫ = 1 :=
      Finset.prod_eq_one fun m hm => by
        have hvec : R'.vec m = R.vec m := by
          simp [R', appliedRecordSeq, (Finset.mem_sdiff.mp hm).2]
        rw [hvec, inner_self_eq_norm_sq_to_K, R.norm_vec m]; simp
    rw [h1, one_mul]
  have hinner : ⟪infiniteProductVec R, infiniteProductVec R'⟫ =
      ∏ m ∈ s, ⟪R.vec m, R'.vec m⟫ :=
    tendsto_nhds_unique (tendsto_inner_infiniteProductVec_of_strongEquiv hstrong)
      (tendsto_const_nhds.congr' hev.symm)
  rw [hinner, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun m hm => ?_
  have hvec : R'.vec m = unitizeOrFallback (F m (R.vec m)) (R.vec m) := by
    simp [R', appliedRecordSeq, hm]
  rw [hvec, ← inner_smul_right, ← eq_unitizeScale_smul]

/-- The induced product state functional $\omega_R(A) =
\langle \bigotimes_m r_m, A \bigotimes_m r_m\rangle$ on the quasi-local $C^*$-algebra
$\mathfrak{A}$. -/
noncomputable def productFunctional (R : RecordSeq H) : quasiLocalAlgebra H →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    { toFun A := ⟪infiniteProductVec R, A.1 (infiniteProductVec R)⟫
      map_add' A₁ A₂ := by
        change ⟪infiniteProductVec R, (A₁.1 + A₂.1) (infiniteProductVec R)⟫ = _
        rw [FunLike.coe_add, Pi.add_apply, inner_add_right]
      map_smul' z A := by
        change ⟪infiniteProductVec R, (z • A.1) (infiniteProductVec R)⟫ = _
        rw [FunLike.coe_smul, Pi.smul_apply, inner_smul_right]; rfl }
    fun A hA => by
      obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA
      change 0 ≤ ⟪infiniteProductVec R, ((star B.1) * B.1) (infiniteProductVec R)⟫
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K]
      exact pow_nonneg (Complex.zero_le_real.mpr (norm_nonneg (B.1 (infiniteProductVec R)))) 2

@[simp] theorem productFunctional_apply (R : RecordSeq H) (A : quasiLocalAlgebra H) :
    productFunctional R A = ⟪infiniteProductVec R, A.1 (infiniteProductVec R)⟫ := by
  unfold productFunctional; rfl

theorem productFunctional_apply_one (R : RecordSeq H) :
    productFunctional R 1 = 1 := by
  rw [productFunctional_apply, OneMemClass.coe_one]
  change ⟪infiniteProductVec R, infiniteProductVec R⟫ = 1
  rw [inner_self_eq_norm_sq_to_K, norm_infiniteProductVec]
  simp

/-- On a single-site generator $(B)_{(m)}$, `productFunctional R` evaluates as
$\langle r_m, B r_m\rangle$. -/
theorem productFunctional_localRegisterOp (R : RecordSeq H) (m : ℕ) (B : H →L[ℂ] H) :
    productFunctional R ⟨localRegisterOp m B, localRegisterOp_mem_quasiLocalAlgebra m B⟩ =
      ⟪R.vec m, B (R.vec m)⟫ :=
  inner_infiniteProductVec_localRegisterOp_self R m B

/-- On finite-support tensor products $\prod_{m \in s} (F_m)_{(m)}$, `productFunctional R`
factorizes as $\prod_{m \in s} \langle r_m, F_m r_m\rangle$. -/
theorem productFunctional_finsetLocalProd (R : RecordSeq H) (s : Finset ℕ) (F : ℕ → H →L[ℂ] H)
    (hmem : finsetLocalProd s F ∈ quasiLocalAlgebra H) :
    productFunctional R ⟨finsetLocalProd s F, hmem⟩ =
      ∏ m ∈ s, ⟪R.vec m, F m (R.vec m)⟫ :=
  inner_infiniteProductVec_finsetLocalProd R s F

/-- The induced product state $\omega_R \in \mathcal{S}(\mathfrak{A})$ as a point of the
weak-$*$ state space `TauCeti.stateSpace (quasiLocalAlgebra H)`. -/
noncomputable def productState (R : RecordSeq H) : WeakDual ℂ (quasiLocalAlgebra H) :=
  (productFunctional R).toWeakDual

@[simp] theorem productState_apply (R : RecordSeq H) (A : quasiLocalAlgebra H) :
    productState R A = productFunctional R A := by
  unfold productState; rfl

theorem productState_mem_stateSpace (R : RecordSeq H) :
    productState R ∈ TauCeti.stateSpace (quasiLocalAlgebra H) :=
  TauCeti.mem_stateSpace_iff_map_one.mpr
    ⟨fun _ ha => (productFunctional R).map_nonneg ha, productFunctional_apply_one R⟩

end PureLocalProduct

section CompleteProductStates

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem star_finsetLocalProd (s : Finset ℕ) (F : ℕ → H →L[ℂ] H) :
    star (finsetLocalProd (H := H) s F) = finsetLocalProd s (fun m => star (F m)) := by
  unfold finsetLocalProd
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.noncommProd_empty, star_one]
    exact (Finset.noncommProd_empty _ _).symm
  | cons m s hm ih =>
    rw [Finset.noncommProd_cons, Finset.noncommProd_cons, star_mul, localRegisterOp_star, ih]
    exact (Finset.noncommProd_commute s (fun k => localRegisterOp k (star (F k))) _ _
      fun k hk => localRegisterOp_commute (ne_of_mem_of_not_mem hk hm).symm _ _).symm

/-- The dense $*$-subalgebra of `quasiLocalAlgebra H` spanned by finite-support tensor products
of single-register operators. -/
private noncomputable def localProductStarSubalgebra :
    StarSubalgebra ℂ (InfiniteTensorSpace H →L[ℂ] InfiniteTensorSpace H) where
  carrier := (Submodule.span ℂ
    {A | ∃ (s : Finset ℕ) (F : ℕ → H →L[ℂ] H), finsetLocalProd s F = A} :
      Set (InfiniteTensorSpace H →L[ℂ] InfiniteTensorSpace H))
  one_mem' := Submodule.subset_span ⟨∅, fun _ => 1, finsetLocalProd_empty _⟩
  mul_mem' {A B} hA hB := by
    change A ∈ Submodule.span ℂ _ at hA
    change B ∈ Submodule.span ℂ _ at hB
    change A * B ∈ Submodule.span ℂ _
    induction hA using Submodule.span_induction generalizing B with
    | mem _ h₁ =>
      rcases h₁ with ⟨s₁, F₁, rfl⟩
      induction hB using Submodule.span_induction with
      | mem _ h₂ =>
        rcases h₂ with ⟨s₂, F₂, rfl⟩
        exact Submodule.subset_span ⟨s₁ ∪ s₂, _, (finsetLocalProd_mul s₁ s₂ F₁ F₂).symm⟩
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
      | smul z x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ z hx
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ (hx hB) (hy hB)
    | smul z x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ z (hx hB)
  add_mem' := (Submodule.span ℂ _).add_mem
  zero_mem' := (Submodule.span ℂ _).zero_mem
  algebraMap_mem' z := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ z (Submodule.subset_span ⟨∅, fun _ => 1, finsetLocalProd_empty _⟩)
  star_mem' {A} hA := by
    change A ∈ Submodule.span ℂ _ at hA
    change star A ∈ Submodule.span ℂ _
    induction hA using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨s, F, rfl⟩
      exact Submodule.subset_span ⟨s, _, (star_finsetLocalProd s F).symm⟩
    | zero => rw [star_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [star_add]; exact Submodule.add_mem _ hx hy
    | smul z x _ hx => rw [star_smul]; exact Submodule.smul_mem _ (star z) hx

private theorem starAlgebra_adjoin_le_localProduct :
    StarAlgebra.adjoin ℂ {A | ∃ (m : ℕ) (B : H →L[ℂ] H), A = localRegisterOp m B} ≤
      (localProductStarSubalgebra (H := H)) := by
  rw [StarAlgebra.adjoin_le_iff]
  rintro _ ⟨m, B, rfl⟩
  exact Submodule.subset_span ⟨{m}, fun _ => B, finsetLocalProd_singleton m (fun _ => B)⟩

/-- Per-register phase shifts $R^\theta = (e^{i\theta_m} r_m)_m$ induce the exact same product
state functional on $\mathfrak{A}$. -/
theorem productFunctional_phaseShift (R : RecordSeq H) (θ : ℕ → ℝ) :
    productFunctional (R.phaseShift θ) = productFunctional R := by
  ext A
  simp only [productFunctional_apply]
  have hcl :
      (quasiLocalAlgebra H : Set (InfiniteTensorSpace H →L[ℂ] InfiniteTensorSpace H)) ⊆
        {T : InfiniteTensorSpace H →L[ℂ] InfiniteTensorSpace H |
          ⟪infiniteProductVec (R.phaseShift θ), T (infiniteProductVec (R.phaseShift θ))⟫ =
            ⟪infiniteProductVec R, T (infiniteProductVec R)⟫} := by
    have hclosed : IsClosed {T : InfiniteTensorSpace H →L[ℂ] InfiniteTensorSpace H |
        ⟪infiniteProductVec (R.phaseShift θ), T (infiniteProductVec (R.phaseShift θ))⟫ =
          ⟪infiniteProductVec R, T (infiniteProductVec R)⟫} :=
      isClosed_eq
        (continuous_const.inner ((ContinuousLinearMap.apply ℂ (InfiniteTensorSpace H)
          (infiniteProductVec (R.phaseShift θ))).continuous))
        (continuous_const.inner ((ContinuousLinearMap.apply ℂ (InfiniteTensorSpace H)
          (infiniteProductVec R)).continuous))
    refine closure_minimal (fun T hT => ?_) hclosed
    have hprod : T ∈ (localProductStarSubalgebra (H := H)) :=
      starAlgebra_adjoin_le_localProduct hT
    clear hT
    change T ∈ Submodule.span ℂ _ at hprod
    induction hprod using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨s, F, rfl⟩
      change ⟪infiniteProductVec (R.phaseShift θ),
          finsetLocalProd s F (infiniteProductVec (R.phaseShift θ))⟫ =
        ⟪infiniteProductVec R, finsetLocalProd s F (infiniteProductVec R)⟫
      rw [inner_infiniteProductVec_finsetLocalProd, inner_infiniteProductVec_finsetLocalProd]
      refine Finset.prod_congr rfl fun m _ => ?_
      rw [RecordSeq.phaseShift_vec, map_smul, inner_smul_left, inner_smul_right,
        ← mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
        Complex.norm_exp_ofReal_mul_I]
      simp
    | zero =>
      change ⟪infiniteProductVec (R.phaseShift θ), (0 : InfiniteTensorSpace H →L[ℂ]
          InfiniteTensorSpace H) (infiniteProductVec (R.phaseShift θ))⟫ =
        ⟪infiniteProductVec R, (0 : InfiniteTensorSpace H →L[ℂ]
          InfiniteTensorSpace H) (infiniteProductVec R)⟫
      simp
    | add x y _ _ hx hy =>
      change ⟪infiniteProductVec (R.phaseShift θ), (x + y) _⟫ = ⟪infiniteProductVec R, (x + y) _⟫
      change ⟪infiniteProductVec (R.phaseShift θ), x _⟫ = ⟪infiniteProductVec R, x _⟫ at hx
      change ⟪infiniteProductVec (R.phaseShift θ), y _⟫ = ⟪infiniteProductVec R, y _⟫ at hy
      rw [FunLike.coe_add, Pi.add_apply, Pi.add_apply,
        inner_add_right, inner_add_right, hx, hy]
    | smul z x _ hx =>
      change ⟪infiniteProductVec (R.phaseShift θ), (z • x) _⟫ = ⟪infiniteProductVec R, (z • x) _⟫
      change ⟪infiniteProductVec (R.phaseShift θ), x _⟫ = ⟪infiniteProductVec R, x _⟫ at hx
      rw [FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply,
        inner_smul_right, inner_smul_right, hx]
  exact hcl A.2

theorem productState_phaseShift (R : RecordSeq H) (θ : ℕ → ℝ) :
    productState (R.phaseShift θ) = productState R := by
  unfold productState; rw [productFunctional_phaseShift]

private theorem sectorRep_inner_sectorVec (R : RecordSeq H) (A : quasiLocalAlgebra H) :
    ⟪sectorVec R, (sectorRep R).toNonUnitalStarAlgHom A (sectorVec R)⟫ =
      productFunctional R A := by
  change ⟪(sectorVec R : InfiniteTensorSpace H),
      (sectorRep R A (sectorVec R) : InfiniteTensorSpace H)⟫ = productFunctional R A
  rw [coe_sectorRep_apply, coe_sectorVec, productFunctional_apply]

/-- Canonical GNS unitary equivalence `(productFunctional R).GNS ≃ₗᵢ[ℂ] sectorSubspace R`
intertwining the GNS representation with `sectorRep R` and sending `gnsVector` to `sectorVec R`. -/
noncomputable def productFunctional_gnsEquiv (R : RecordSeq H) :
    (productFunctional R).GNS ≃ₗᵢ[ℂ] sectorSubspace R :=
  (productFunctional R).gnsEquiv (sectorRep R).toNonUnitalStarAlgHom (sectorVec R)
    (sectorRep_denseRange_sectorVec R) (sectorRep_inner_sectorVec R)

theorem productFunctional_gnsEquiv_intertwines (R : RecordSeq H)
    (A : quasiLocalAlgebra H) (v : (productFunctional R).GNS) :
    productFunctional_gnsEquiv R ((productFunctional R).gnsStarAlgHom A v) =
      sectorRep R A (productFunctional_gnsEquiv R v) := by
  unfold productFunctional_gnsEquiv
  exact (productFunctional R).gnsEquiv_intertwines_unital (sectorRep R) (sectorVec R)
    (sectorRep_denseRange_sectorVec R) (sectorRep_inner_sectorVec R) A v

theorem productFunctional_gnsEquiv_gnsVector (R : RecordSeq H) :
    productFunctional_gnsEquiv R (productFunctional R).gnsVector = sectorVec R := by
  unfold productFunctional_gnsEquiv
  exact (productFunctional R).gnsEquiv_apply_gnsVector (sectorRep R) (sectorVec R)
    (sectorRep_denseRange_sectorVec R) (sectorRep_inner_sectorVec R)

private theorem starAlgHom_isIrreducible_of_linearIsometryEquiv
    {A H₁ H₂ : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)}
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (hU : ∀ a v, U (π₁ a v) = π₂ a (U v))
    (hirr : π₂.IsIrreducible) : π₁.IsIrreducible := by
  rw [StarAlgHom.isIrreducible_iff,
    NonUnitalStarAlgHom.isIrreducible_iff_nontrivial_and_forall_denseRange] at hirr ⊢
  refine ⟨?_, fun ξ hξ x => ?_⟩
  · rcases hirr.1 with ⟨x, y, hxy⟩
    exact ⟨⟨U.symm x, U.symm y, fun h => hxy (U.symm.injective h)⟩⟩
  · have hUξ : U ξ ≠ 0 := fun h0 => hξ (U.injective (by simpa using h0))
    have hcl := hirr.2 (U ξ) hUξ (U x)
    rw [Metric.mem_closure_iff]
    intro ε hε
    rcases Metric.mem_closure_iff.mp hcl ε hε with ⟨_, ⟨a, rfl⟩, hdist⟩
    refine ⟨π₁ a ξ, ⟨a, rfl⟩, ?_⟩
    rw [dist_eq_norm, ← U.norm_map, map_sub, hU, ← dist_eq_norm]
    exact hdist

/-- The induced product state `productState R` is a pure state on the quasi-local $C^*$-algebra
$\mathfrak{A}$. -/
theorem productState_pure (R : RecordSeq H) :
    productState R ∈ extremePoints ℝ (TauCeti.stateSpace (quasiLocalAlgebra H)) := by
  rw [productState, PositiveLinearMap.toWeakDual_mem_extremePoints_stateSpace_iff_isIrreducible
    (productFunctional_apply_one R)]
  exact starAlgHom_isIrreducible_of_linearIsometryEquiv (productFunctional_gnsEquiv R)
    (productFunctional_gnsEquiv_intertwines R) (sectorRep_isIrreducible R)

end CompleteProductStates
end ProductStates
end Papers.arxiv_2609_37375
