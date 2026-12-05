module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jahangir Cheshmavar,
"Adaptive resolution frames: A multilevel framework in Hilbert spaces",
arXiv:2608.18879 (v1), https://arxiv.org/abs/2608.18879.
Original paper copyright (c) 2026 Jahangir Cheshmavar, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2608_18879/README.md.
-/

public import Papers.arxiv_2608_18879.BlockIteration
public import Papers.arxiv_2608_18879.Perturbation
public import Papers.arxiv_2608_18879.ScalarPreconditioning
public import Papers.arxiv_2608_18879.SpectralCounterexample
public import Papers.arxiv_2608_18879.Truncation

/-!
# Infinite-Dimensional Multilevel Joint Non-Vacuity Witnesses

Concrete infinite-dimensional separable multilevel Hilbert space `exInfSpace = ℓ²(ℕ, ℝ²)` with an
explicit `AR`-frame (`A = 1, B = 2`), orthogonal level decomposition, strictly lower-triangular
shift `exInfShift`, tight-spectral minimax preconditioner (`‖1 - D_{α^*} ∘L S‖ = 1 / 3`), and
small perturbation `exInfPerturbedFrame`, jointly instantiating the main theorems across Sections 1
and 2, together with a complex (`𝕜 = ℂ`) preconditioning witness on `ce1Space = ℓ²(ℕ, ℓ²(ℤ, ℂ))`,
inside `namespace Papers.«arxiv-2608.18879»`.

## Main declarations

- `Papers.«arxiv-2608.18879».exInfSpace`, `Papers.«arxiv-2608.18879».exInfFrame`,
  `Papers.«arxiv-2608.18879».exInfWeights`, `Papers.«arxiv-2608.18879».exInfPartition`,
  `Papers.«arxiv-2608.18879».isARFrameWithBounds_exInfFrame`,
  `Papers.«arxiv-2608.18879».isOrthogonalLevelDecomp_exInfFrame`,
  `Papers.«arxiv-2608.18879».exInfShift`, `Papers.«arxiv-2608.18879».exInfShift_mapsTo`,
  `Papers.«arxiv-2608.18879».norm_arFrameEquiv_symm_comp_exInfShift_lt_one`,
  `Papers.«arxiv-2608.18879».exInf_scalarPrecond_optimal_eq`,
  `Papers.«arxiv-2608.18879».exInfPerturbedFrame`,
  `Papers.«arxiv-2608.18879».norm_arAnalysisCLM_sub_exInf_lt`,
  `Papers.«arxiv-2608.18879».hasSum_arCanonicalReconstruct_neumann_exInf`,
  `Papers.«arxiv-2608.18879».exInf_joint_witness_instantiates_main_theorems`,
  `Papers.«arxiv-2608.18879».ce1_preconditioning_complex_witness`.

## Source correspondence

Intended-domain joint witnesses for Sections 1 and 2 (`\label{Sec1}`, `\label{Prop.1}`,
`\label{Prop.22}`, `\label{Prop.2}`, `\label{Prop.3}`) of `AR-Frames.tex` (`arXiv:2608.18879v1`).
-/

public noncomputable section

namespace Papers.arxiv_2608_18879

open Function Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal lp

section InfiniteDimJointWitness

private lemma lp_norm_sq_eq_tsum_jw {α : Type*} {E : α → Type*}
    [∀ a, NormedAddCommGroup (E a)] (x : lp E 2) :
    ‖x‖ ^ 2 = ∑' a, ‖x a‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

/-- Infinite-dimensional separable multilevel Hilbert space `ℓ²(ℕ, ℝ²)`. -/
abbrev exInfSpace : Type := lp (fun _ : ℕ ↦ EuclideanSpace ℝ (Fin 2)) 2

/-- Coordinate basis at every resolution level `k : ℕ`: `f (k, 0) = e_{k, 0}`,
`f (k, 1) = e_{k, 1}`. -/
def exInfFrame (p : ℕ × Fin 2) : exInfSpace :=
  lp.single 2 p.1 (if p.2 = 0 then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![0, 1])

/-- Positive multi-level weights `w (k, 0) = 1`, `w (k, 1) = 2`. -/
def exInfWeights (p : ℕ × Fin 2) : ℝ :=
  if p.2 = 0 then 1 else 2

/-- Levelwise index partition `exInfPartition k := {p : ℕ × Fin 2 | p.1 = k}`. -/
def exInfPartition (k : ℕ) : Set (ℕ × Fin 2) :=
  {p : ℕ × Fin 2 | p.1 = k}

private lemma isIndexPartition_exInfPartition : IsIndexPartition exInfPartition := by
  rw [isIndexPartition_iff]
  refine ⟨fun j k hjk ↦ ?_, Set.eq_univ_iff_forall.mpr fun p ↦ Set.mem_iUnion.mpr ⟨p.1, rfl⟩⟩
  rw [Function.onFun, Set.disjoint_left]
  intro p hpj hpk
  exact hjk (hpj.symm.trans hpk)

private lemma inner_exInfFrame (k : ℕ) (j : Fin 2) (x : exInfSpace) :
    ⟪exInfFrame (k, j), x⟫_ℝ = x k j := by
  rw [exInfFrame, lp.inner_single_left]
  fin_cases j <;> simp [PiLp.inner_apply, Fin.sum_univ_two]

/-- `(exInfFrame, exInfWeights, exInfPartition)` is an infinite-dimensional `AR`-frame on
`exInfSpace` with sharp bounds `A = 1` and `B = 2`. -/
theorem isARFrameWithBounds_exInfFrame :
    IsARFrameWithBounds ℝ exInfFrame exInfWeights exInfPartition 1 2 := by
  have hw : ∀ p, 0 < exInfWeights p := fun p ↦ by
    dsimp [exInfWeights]; split_ifs <;> norm_num
  refine isARFrameWithBounds_iff.mpr
    ⟨hw, isIndexPartition_exInfPartition, by norm_num, by norm_num, fun x ↦ ?_⟩
  let heqv (k : ℕ) : Fin 2 ≃ ↥(exInfPartition k) :=
    { toFun j := ⟨(k, j), rfl⟩
      invFun p := p.1.2
      left_inv _ := rfl
      right_inv p := Subtype.ext (Prod.ext p.2.symm rfl) }
  have hsum_lvl : ∀ k : ℕ, Summable (fun p : ↥(exInfPartition k) ↦
      exInfWeights p * ‖⟪exInfFrame p, x⟫_ℝ‖ ^ 2) := fun k ↦
    have : Finite ↥(exInfPartition k) := Finite.of_equiv (Fin 2) (heqv k)
    Summable.of_finite
  have htsum_lvl : ∀ k : ℕ, (∑' p : ↥(exInfPartition k),
      exInfWeights p * ‖⟪exInfFrame p, x⟫_ℝ‖ ^ 2) = x k 0 ^ 2 + 2 * x k 1 ^ 2 := fun k ↦ by
    rw [← (heqv k).tsum_eq, tsum_fintype, Fin.sum_univ_two]
    dsimp [heqv]
    rw [inner_exInfFrame, inner_exInfFrame]
    simp [exInfWeights, sq_abs]
  have hnorm_k : ∀ k : ℕ, ‖x k‖ ^ 2 = x k 0 ^ 2 + x k 1 ^ 2 := fun k ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hx_sum : Summable (fun k : ℕ ↦ ‖x k‖ ^ 2) := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    simpa only [h2, Real.rpow_two] using (lp.memℓp x).summable (by norm_num)
  have hx_tsum : (∑' k : ℕ, ‖x k‖ ^ 2) = ‖x‖ ^ 2 := (lp_norm_sq_eq_tsum_jw x).symm
  have hsum_tot' : Summable (fun k : ℕ ↦ x k 0 ^ 2 + 2 * x k 1 ^ 2) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) (hx_sum.mul_left 2)
    rw [hnorm_k k]
    nlinarith [sq_nonneg (x k 0)]
  have hsum_tot : Summable (fun k : ℕ ↦
      ∑' p : ↥(exInfPartition k), exInfWeights p * ‖⟪exInfFrame p, x⟫_ℝ‖ ^ 2) := by
    simpa only [htsum_lvl] using hsum_tot'
  refine ⟨hsum_lvl, hsum_tot, ?_, ?_⟩
  · simp_rw [htsum_lvl]
    rw [one_mul, ← hx_tsum]
    refine hx_sum.tsum_le_tsum (fun k ↦ ?_) hsum_tot'
    rw [hnorm_k k]
    nlinarith [sq_nonneg (x k 1)]
  · simp_rw [htsum_lvl]
    calc ∑' k : ℕ, (x k 0 ^ 2 + 2 * x k 1 ^ 2)
        ≤ ∑' k : ℕ, 2 * ‖x k‖ ^ 2 :=
          hsum_tot'.tsum_le_tsum (fun k ↦ by rw [hnorm_k k]; nlinarith [sq_nonneg (x k 0)])
            (hx_sum.mul_left 2)
      _ = 2 * ‖x‖ ^ 2 := by rw [tsum_mul_left, hx_tsum]

/-- The resolution subspaces `arLevelSubspace ℝ exInfFrame exInfPartition k` are pairwise
orthogonal. -/
theorem isOrthogonalLevelDecomp_exInfFrame :
    IsOrthogonalLevelDecomp ℝ exInfFrame exInfPartition := by
  rw [isOrthogonalLevelDecomp_iff_inner_eq_zero]
  intro k j hkj p hp q hq
  rw [exInfFrame, exInfFrame, lp.inner_single_left]
  have hpq : p.1 ≠ q.1 := by rw [hp, hq]; exact hkj
  have hzero : (lp.single (E := fun _ : ℕ ↦ EuclideanSpace ℝ (Fin 2)) 2 q.1
      (if q.2 = 0 then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![0, 1]) :
      ℕ → EuclideanSpace ℝ (Fin 2)) p.1 = 0 :=
    lp.single_apply_ne (E := fun _ : ℕ ↦ EuclideanSpace ℝ (Fin 2)) 2 q.1 _ hpq
  change ⟪if p.2 = 0 then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![0, 1],
      (lp.single (E := fun _ : ℕ ↦ EuclideanSpace ℝ (Fin 2)) 2 q.1
        (if q.2 = 0 then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![0, 1]) :
        ℕ → EuclideanSpace ℝ (Fin 2)) p.1⟫_ℝ = 0
  rw [hzero, inner_zero_right]

/-- Every resolution level `arLevelSubspace ℝ exInfFrame exInfPartition k` is finite-dimensional
(spanned by two basis vectors). -/
instance instFiniteDimensionalExInfLevelSubspace (k : ℕ) :
    FiniteDimensional ℝ ↥(arLevelSubspace ℝ exInfFrame exInfPartition k) := by
  have himg : exInfFrame '' exInfPartition k ⊆ {exInfFrame (k, 0), exInfFrame (k, 1)} := by
    rintro _ ⟨⟨k', j⟩, hk', rfl⟩
    have hk : k' = k := hk'
    subst hk
    fin_cases j <;> simp
  have : FiniteDimensional ℝ
      ↥(Submodule.span ℝ ({exInfFrame (k, 0), exInfFrame (k, 1)} : Set exInfSpace)) :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_singleton _).insert _)
  have hle : arLevelSubspace ℝ exInfFrame exInfPartition k ≤
      Submodule.span ℝ ({exInfFrame (k, 0), exInfFrame (k, 1)} : Set exInfSpace) := by
    rw [arLevelSubspace_def]
    exact Submodule.topologicalClosure_minimal _ (Submodule.span_mono himg)
      (Submodule.span ℝ ({exInfFrame (k, 0), exInfFrame (k, 1)} :
        Set exInfSpace)).isClosed_of_finiteDimensional
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

private def exInfShiftFun (x : exInfSpace) : exInfSpace :=
  ⟨fun k ↦ match k with | 0 => 0 | k + 1 => (1 / 2 : ℝ) • x k, by
    have hp2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    refine memℓp_gen ?_
    rw [hp2]
    have hx2 : Summable (fun k : ℕ ↦ ‖x k‖ ^ 2) := by
      simpa only [hp2, Real.rpow_two] using (lp.memℓp x).summable (by norm_num)
    have hsum : Summable (fun k : ℕ ↦ ‖(1 / 2 : ℝ) • x k‖ ^ 2) := by
      simp_rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_pow]
      exact hx2.mul_left _
    rw [← summable_nat_add_iff 1]
    simpa only [Real.rpow_two] using hsum⟩

/-- Strictly lower-triangular level-shift operator `T x = (1 / 2) • rightShift x` on `exInfSpace`.
-/
def exInfShift : exInfSpace →L[ℝ] exInfSpace :=
  LinearMap.mkContinuous
    { toFun := exInfShiftFun
      map_add' x y := by
        refine Subtype.ext (funext fun k ↦ ?_)
        rw [lp.coeFn_add, Pi.add_apply]
        rcases k with _ | k
        · change (0 : EuclideanSpace ℝ (Fin 2)) = 0 + 0; rw [add_zero]
        · change (1 / 2 : ℝ) • (x k + y k) = (1 / 2 : ℝ) • x k + (1 / 2 : ℝ) • y k
          rw [smul_add]
      map_smul' c x := by
        refine Subtype.ext (funext fun k ↦ ?_)
        rw [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply]
        rcases k with _ | k
        · change (0 : EuclideanSpace ℝ (Fin 2)) = c • 0; rw [smul_zero]
        · change (1 / 2 : ℝ) • (c • x k) = c • ((1 / 2 : ℝ) • x k)
          rw [smul_comm] }
    (1 / 2) fun x ↦ by
      refine lp.norm_le_of_tsum_le (by norm_num) (by positivity) ?_
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [h2]
      simp_rw [Real.rpow_two]
      have hx2 : Summable (fun k : ℕ ↦ ‖x k‖ ^ 2) := by
        simpa only [h2, Real.rpow_two] using (lp.memℓp x).summable (by norm_num)
      have hsum0 : Summable (fun k : ℕ ↦ ‖(1 / 2 : ℝ) • x k‖ ^ 2) := by
        simp_rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_pow]
        exact hx2.mul_left _
      have hsum : Summable (fun k : ℕ ↦ ‖exInfShiftFun x k‖ ^ 2) :=
        (summable_nat_add_iff 1).mp hsum0
      have htsum : (∑' k : ℕ, ‖exInfShiftFun x k‖ ^ 2) = (1 / 2 : ℝ) ^ 2 * ‖x‖ ^ 2 := by
        rw [hsum.tsum_eq_zero_add]
        change ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 +
            ∑' k : ℕ, ‖(1 / 2 : ℝ) • x k‖ ^ 2 = (1 / 2 : ℝ) ^ 2 * ‖x‖ ^ 2
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
          norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_pow,
          tsum_mul_left, ← lp_norm_sq_eq_tsum_jw x]
      exact (htsum.trans (mul_pow _ _ _).symm).le

private lemma exInf_mem_level_coord_eq_zero (k : ℕ) {x : exInfSpace}
    (hx : x ∈ arLevelSubspace ℝ exInfFrame exInfPartition k) {j : ℕ} (hj : j ≠ k) : x j = 0 := by
  let K : Submodule ℝ exInfSpace :=
    { carrier := {y : exInfSpace | ∀ j ≠ k, y j = 0}
      add_mem' ha hb j hj := by simp [ha j hj, hb j hj]
      zero_mem' _ _ := rfl
      smul_mem' c y hy j hj := by simp [hy j hj] }
  have hKclosed : IsClosed (K : Set exInfSpace) := by
    have heq : (K : Set exInfSpace) =
        ⋂ m : {m : ℕ // m ≠ k}, (fun y : exInfSpace ↦ y m.1) ⁻¹' {0} := by
      ext y
      simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
        Subtype.forall]
      rfl
    rw [heq]
    exact isClosed_iInter fun m ↦ isClosed_singleton.preimage
      (lp.evalCLM ℝ (fun _ : ℕ ↦ EuclideanSpace ℝ (Fin 2)) 2 m.1).continuous
  have hsub : arLevelSubspace ℝ exInfFrame exInfPartition k ≤ K := by
    rw [arLevelSubspace_def]
    refine Submodule.topologicalClosure_minimal _ ?_ hKclosed
    rw [Submodule.span_le]
    rintro _ ⟨p, hp, rfl⟩ m hm
    have hp' : p.1 = k := hp
    exact lp.single_apply_ne (E := fun _ : ℕ ↦ EuclideanSpace ℝ (Fin 2)) 2 p.1 _
      (fun h ↦ hm (h.trans hp'))
  exact hsub hx j hj

/-- `exInfShift` maps `arLevelSubspace ℝ exInfFrame exInfPartition k` into level `k + 1`. -/
theorem exInfShift_mapsTo (k : ℕ) :
    ∀ x ∈ arLevelSubspace ℝ exInfFrame exInfPartition k,
      exInfShift x ∈ arLevelSubspace ℝ exInfFrame exInfPartition (k + 1) := by
  intro x hx
  have hsingle : exInfShift x = lp.single 2 (k + 1) ((1 / 2 : ℝ) • x k) := by
    ext m j
    rcases eq_or_ne m (k + 1) with rfl | hm
    · change ((1 / 2 : ℝ) • x k) j = ((lp.single (E := fun _ : ℕ ↦ EuclideanSpace ℝ (Fin 2))
          2 (k + 1) ((1 / 2 : ℝ) • x k) : ℕ → EuclideanSpace ℝ (Fin 2)) (k + 1)) j
      rw [lp.single_apply_self]
    · have h1 : (lp.single (E := fun _ : ℕ ↦ EuclideanSpace ℝ (Fin 2)) 2 (k + 1)
          ((1 / 2 : ℝ) • x k) : ℕ → EuclideanSpace ℝ (Fin 2)) m = 0 :=
        lp.single_apply_ne (E := fun _ : ℕ ↦ EuclideanSpace ℝ (Fin 2)) 2 (k + 1) _ hm
      change (exInfShiftFun x m) j = ((lp.single (E := fun _ : ℕ ↦ EuclideanSpace ℝ (Fin 2))
          2 (k + 1) ((1 / 2 : ℝ) • x k) : ℕ → EuclideanSpace ℝ (Fin 2)) m) j
      rw [h1, PiLp.zero_apply]
      rcases m with _ | m
      · rfl
      · change ((1 / 2 : ℝ) • x m) j = 0
        rw [exInf_mem_level_coord_eq_zero k hx (fun h ↦ hm (congrArg Nat.succ h)), smul_zero,
          PiLp.zero_apply]
  have hmem_level : ∀ y : EuclideanSpace ℝ (Fin 2),
      lp.single 2 (k + 1) y ∈ arLevelSubspace ℝ exInfFrame exInfPartition (k + 1) := by
    intro y
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have hy : y = y 0 • e₀ + y 1 • e₁ := by
      ext j
      fin_cases j <;> simp [e₀, e₁]
    have h0 : lp.single (E := fun _ : ℕ ↦ EuclideanSpace ℝ (Fin 2)) 2 (k + 1) e₀ ∈
        arLevelSubspace ℝ exInfFrame exInfPartition (k + 1) :=
      mem_arLevelSubspace_of_mem (k := k + 1) (i := (k + 1, 0)) rfl
    have h1 : lp.single (E := fun _ : ℕ ↦ EuclideanSpace ℝ (Fin 2)) 2 (k + 1) e₁ ∈
        arLevelSubspace ℝ exInfFrame exInfPartition (k + 1) :=
      mem_arLevelSubspace_of_mem (k := k + 1) (i := (k + 1, 1)) rfl
    have hsum : lp.single (E := fun _ : ℕ ↦ EuclideanSpace ℝ (Fin 2)) 2 (k + 1) y =
        y 0 • lp.single (E := fun _ : ℕ ↦ EuclideanSpace ℝ (Fin 2)) 2 (k + 1) e₀ +
          y 1 • lp.single (E := fun _ : ℕ ↦ EuclideanSpace ℝ (Fin 2)) 2 (k + 1) e₁ := by
      nth_rw 1 [hy]
      rw [lp.single_add, lp.single_smul, lp.single_smul]
    rw [hsum]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)
  rw [hsingle]
  exact hmem_level ((1 / 2 : ℝ) • x k)

/-- Contraction bound `‖S⁻¹ ∘L exInfShift‖ ≤ 1 / 2 < 1` on `exInfSpace`. -/
theorem norm_arFrameEquiv_symm_comp_exInfShift_lt_one :
    ‖((arFrameEquiv isARFrameWithBounds_exInfFrame).symm : exInfSpace →L[ℝ] exInfSpace) ∘L
      exInfShift‖ < 1 := by
  have hSinv : ‖((arFrameEquiv isARFrameWithBounds_exInfFrame).symm :
      exInfSpace →L[ℝ] exInfSpace)‖ ≤ 1 := by
    simpa only [inv_one] using norm_arFrameEquiv_symm_le isARFrameWithBounds_exInfFrame
  have hT : ‖exInfShift‖ ≤ 1 / 2 := LinearMap.mkContinuous_norm_le _ (by norm_num) _
  have hprod : ‖((arFrameEquiv isARFrameWithBounds_exInfFrame).symm :
      exInfSpace →L[ℝ] exInfSpace) ∘L exInfShift‖ ≤ 1 * (1 / 2) :=
    (opNorm_comp_le _ _).trans (mul_le_mul hSinv hT (norm_nonneg _) zero_le_one)
  linarith

private lemma mem_spectrum_of_eigenvector {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (T : E →L[𝕜] E) {u : E} (hu : u ≠ 0) {μ : ℝ}
    (heig : T u = (μ : 𝕜) • u) : (μ : 𝕜) ∈ spectrum 𝕜 T := by
  intro hunit
  have hinj : Injective (algebraMap 𝕜 (E →L[𝕜] E) (μ : 𝕜) - T) :=
    (ContinuousLinearMap.isUnit_iff_bijective.mp hunit).1
  have h0 : (algebraMap 𝕜 (E →L[𝕜] E) (μ : 𝕜) - T) u =
      (algebraMap 𝕜 (E →L[𝕜] E) (μ : 𝕜) - T) 0 := by
    rw [map_zero, sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, heig,
      sub_self]
  exact hu (hinj h0)

private lemma exInf_levelFrameCLM_eigenvector (k : ℕ) (j : Fin 2) :
    let u : ↥(arLevelSubspace ℝ exInfFrame exInfPartition k) :=
      ⟨exInfFrame (k, j), mem_arLevelSubspace_of_mem rfl⟩
    arLevelFrameCLM isARFrameWithBounds_exInfFrame.isWeightedBessel exInfPartition k u =
      (if j = 0 then (1 : ℝ) else 2) • u := by
  intro u
  refine Subtype.ext ?_
  have hsum := hasSum_coe_arLevelFrameCLM isARFrameWithBounds_exInfFrame.isWeightedBessel
    exInfPartition k u
  let heqv : Fin 2 ≃ ↥(exInfPartition k) :=
    { toFun m := ⟨(k, m), rfl⟩
      invFun p := p.1.2
      left_inv _ := rfl
      right_inv p := Subtype.ext (Prod.ext p.2.symm rfl) }
  rw [← hsum.tsum_eq, ← heqv.tsum_eq, tsum_fintype, Fin.sum_univ_two]
  dsimp [heqv, u]
  rw [inner_exInfFrame, inner_exInfFrame]
  fin_cases j <;> simp [exInfFrame, exInfWeights]

/-- Exact tight-spectral minimax error `‖1 - D_{α^*} ∘L S‖ = 1 / 3` on `exInfSpace`. -/
theorem exInf_scalarPrecond_optimal_eq :
    let hhi : ∀ k, arLevelFrameCLM isARFrameWithBounds_exInfFrame.isWeightedBessel
        exInfPartition k ≤ (fun _ : ℕ ↦ (2 : ℝ)) k •
          (1 : ↥(arLevelSubspace ℝ exInfFrame exInfPartition k) →L[ℝ] _) :=
      fun k ↦ arLevelFrameCLM_le_smul_one isARFrameWithBounds_exInfFrame
        isOrthogonalLevelDecomp_exInfFrame k
    ‖1 - arScalarPrecond isARFrameWithBounds_exInfFrame isOrthogonalLevelDecomp_exInfFrame
        (fun _ ↦ arOptimalAlpha 1 2)
        (bddAbove_arOptimalAlpha_norm isARFrameWithBounds_exInfFrame
          isOrthogonalLevelDecomp_exInfFrame (fun _ ↦ zero_lt_one) (fun _ ↦ by norm_num) hhi) ∘L
        arFrameCLM isARFrameWithBounds_exInfFrame.isWeightedBessel‖ = 1 / 3 := by
  intro hhi
  have hlow : ∀ k, (fun _ : ℕ ↦ (1 : ℝ)) k •
      (1 : ↥(arLevelSubspace ℝ exInfFrame exInfPartition k) →L[ℝ] _) ≤
      arLevelFrameCLM isARFrameWithBounds_exInfFrame.isWeightedBessel exInfPartition k :=
    fun k ↦ smul_one_le_arLevelFrameCLM isARFrameWithBounds_exInfFrame
      isOrthogonalLevelDecomp_exInfFrame k
  have hspec1 : ∀ k, (1 : ℝ) ∈ spectrum ℝ (arLevelFrameCLM
      isARFrameWithBounds_exInfFrame.isWeightedBessel exInfPartition k) := fun k ↦ by
    let u : ↥(arLevelSubspace ℝ exInfFrame exInfPartition k) :=
      ⟨exInfFrame (k, 0), mem_arLevelSubspace_of_mem rfl⟩
    have hu : u ≠ 0 := fun h ↦ by
      have h0 := congrArg (fun z : ↥(arLevelSubspace ℝ exInfFrame exInfPartition k) ↦
        ((z : exInfSpace) k) 0) h
      simp [u, exInfFrame] at h0
    exact mem_spectrum_of_eigenvector _ hu (exInf_levelFrameCLM_eigenvector k 0)
  rw [norm_arScalarPrecondError_optimal_eq (A_k := fun _ ↦ (1 : ℝ)) (B_k := fun _ ↦ (2 : ℝ))
    isARFrameWithBounds_exInfFrame isOrthogonalLevelDecomp_exInfFrame (fun _ ↦ zero_lt_one)
    (fun _ ↦ by norm_num) hlow hhi hspec1]
  norm_num [ciSup_const]

/-- Perturbed infinite-dimensional frame modifying only `(0, 0)` by `(1 / 4) • f (0, 1)`. -/
def exInfPerturbedFrame (p : ℕ × Fin 2) : exInfSpace :=
  if p = (0, 0) then exInfFrame (0, 0) + (1 / 4 : ℝ) • exInfFrame (0, 1) else exInfFrame p

private lemma abs_coord_zero_le_norm_jw (x : exInfSpace) (j : Fin 2) : |x 0 j| ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg x)
  have hx2 : Summable (fun k : ℕ ↦ ‖x k‖ ^ 2) := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    simpa only [h2, Real.rpow_two] using (lp.memℓp x).summable (by norm_num)
  have hle0 : ‖x 0‖ ^ 2 ≤ ‖x‖ ^ 2 :=
    (hx2.le_tsum 0 (fun _ _ ↦ sq_nonneg _)).trans_eq (lp_norm_sq_eq_tsum_jw x).symm
  have h0j : x 0 j ^ 2 ≤ ‖x 0‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    fin_cases j <;> simp [Real.norm_eq_abs, sq_abs, sq_nonneg]
  simpa only [sq_abs] using h0j.trans hle0

/-- `(exInfPerturbedFrame, exInfWeights)` is weighted Bessel on `exInfSpace`. -/
theorem isWeightedBessel_exInfPerturbedFrame :
    IsWeightedBessel ℝ exInfPerturbedFrame exInfWeights := by
  have hw : ∀ p, 0 < exInfWeights p := fun p ↦ by
    dsimp [exInfWeights]; split_ifs <;> norm_num
  refine isWeightedBessel_iff.mpr ⟨4, isWeightedBesselWithBound_iff.mpr
    ⟨hw, by norm_num, fun x ↦ ?_⟩⟩
  have hf_sum : Summable (fun p : ℕ × Fin 2 ↦ exInfWeights p * ‖⟪exInfFrame p, x⟫_ℝ‖ ^ 2) :=
    isARFrameWithBounds_exInfFrame.summable_total x
  have hsum : Summable (fun p : ℕ × Fin 2 ↦
      exInfWeights p * ‖⟪exInfPerturbedFrame p, x⟫_ℝ‖ ^ 2) := by
    let δ : ℝ := exInfWeights (0, 0) * ‖⟪exInfPerturbedFrame (0, 0), x⟫_ℝ‖ ^ 2 -
      exInfWeights (0, 0) * ‖⟪exInfFrame (0, 0), x⟫_ℝ‖ ^ 2
    refine (hf_sum.add (hasSum_ite_eq (0, 0) δ).summable).congr fun p ↦ ?_
    rcases eq_or_ne p (0, 0) with rfl | hp
    · simp [δ]
    · simp [exInfPerturbedFrame, hp]
  have hpt : ∀ p : ℕ × Fin 2, exInfWeights p * ‖⟪exInfPerturbedFrame p, x⟫_ℝ‖ ^ 2 ≤
      exInfWeights p * ‖⟪exInfFrame p, x⟫_ℝ‖ ^ 2 +
        (if p = (0, 0) then (2 : ℝ) * ‖x‖ ^ 2 else 0) := by
    intro p
    rcases eq_or_ne p (0, 0) with rfl | hp
    · simp only [↓reduceIte, exInfPerturbedFrame, exInfWeights, Fin.isValue]
      have hx0 : |x 0 0| ≤ ‖x‖ := abs_coord_zero_le_norm_jw x 0
      have hx1 : |x 0 1| ≤ ‖x‖ := abs_coord_zero_le_norm_jw x 1
      rw [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
        inner_exInfFrame, inner_exInfFrame, one_mul, Real.norm_eq_abs, sq_abs]
      have hsq : (x 0 0 + 1 / 4 * x 0 1) ^ 2 ≤ 2 * ‖x‖ ^ 2 := by
        have ha : |x 0 0 + 1 / 4 * x 0 1| ≤ 5 / 4 * ‖x‖ := by
          calc |x 0 0 + 1 / 4 * x 0 1| ≤ |x 0 0| + |1 / 4 * x 0 1| := abs_add_le _ _
            _ = |x 0 0| + 1 / 4 * |x 0 1| := by
                rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
            _ ≤ ‖x‖ + 1 / 4 * ‖x‖ := add_le_add hx0 (mul_le_mul_of_nonneg_left hx1 (by norm_num))
            _ = 5 / 4 * ‖x‖ := by ring
        have h2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
        rw [sq_abs] at h2
        nlinarith [sq_nonneg ‖x‖]
      nlinarith [sq_nonneg (x 0 0)]
    · simp [exInfPerturbedFrame, hp]
  have hhas_ite : HasSum (fun p : ℕ × Fin 2 ↦
      if p = (0, 0) then (2 : ℝ) * ‖x‖ ^ 2 else 0) (2 * ‖x‖ ^ 2) :=
    hasSum_ite_eq _ _
  refine ⟨hsum, ?_⟩
  calc ∑' p : ℕ × Fin 2, exInfWeights p * ‖⟪exInfPerturbedFrame p, x⟫_ℝ‖ ^ 2
      ≤ ∑' p : ℕ × Fin 2, (exInfWeights p * ‖⟪exInfFrame p, x⟫_ℝ‖ ^ 2 +
          if p = (0, 0) then (2 : ℝ) * ‖x‖ ^ 2 else 0) :=
        hsum.tsum_le_tsum hpt (hf_sum.add hhas_ite.summable)
    _ = (∑' p : ℕ × Fin 2, exInfWeights p * ‖⟪exInfFrame p, x⟫_ℝ‖ ^ 2) + 2 * ‖x‖ ^ 2 := by
        rw [hf_sum.tsum_add hhas_ite.summable, hhas_ite.tsum_eq]
    _ ≤ 2 * ‖x‖ ^ 2 + 2 * ‖x‖ ^ 2 :=
        add_le_add (isARFrameWithBounds_exInfFrame.tsum_le_upper x) le_rfl
    _ = 4 * ‖x‖ ^ 2 := by ring

/-- Smallness bound `‖T₁ - T₂‖ < √(2 + 1) - √2` on the infinite-dimensional space `exInfSpace`.
-/
theorem norm_arAnalysisCLM_sub_exInf_lt :
    ‖arAnalysisCLM isARFrameWithBounds_exInfFrame.isWeightedBessel -
      arAnalysisCLM isWeightedBessel_exInfPerturbedFrame‖ <
      Real.sqrt (2 + 1) - Real.sqrt 2 := by
  have hE : ‖arAnalysisCLM isARFrameWithBounds_exInfFrame.isWeightedBessel -
      arAnalysisCLM isWeightedBessel_exInfPerturbedFrame‖ ≤ 1 / 4 := by
    refine opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    have hpt : (arAnalysisCLM isARFrameWithBounds_exInfFrame.isWeightedBessel -
        arAnalysisCLM isWeightedBessel_exInfPerturbedFrame) x =
        lp.single 2 (0, 0) (-(1 / 4) * x 0 1) := by
      ext p
      rw [sub_apply, lp.coeFn_sub, Pi.sub_apply, arAnalysisCLM_apply, arAnalysisCLM_apply]
      rcases eq_or_ne p (0, 0) with rfl | hp
      · rw [lp.single_apply_self]
        simp [exInfWeights, exInfPerturbedFrame, inner_add_left, inner_smul_left,
          inner_exInfFrame]
      · rw [lp.single_apply_ne (E := fun _ : ℕ × Fin 2 ↦ ℝ) 2 (0, 0) _ hp]
        simp [exInfPerturbedFrame, hp]
    rw [hpt, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), Real.norm_eq_abs, abs_mul,
      abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    exact mul_le_mul_of_nonneg_left (abs_coord_zero_le_norm_jw x 1) (by norm_num)
  have hs : 1 / 4 < Real.sqrt (2 + 1) - Real.sqrt 2 := by
    have hlt : (1 / 4 + Real.sqrt 2) ^ 2 < 2 + 1 := by
      have h2 : Real.sqrt 2 < 3 / 2 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
    have hrt : 1 / 4 + Real.sqrt 2 < Real.sqrt (2 + 1) := by
      rw [Real.lt_sqrt (by positivity)]
      exact hlt
    linarith
  exact hE.trans_lt hs

/-- Convergent Neumann-series representation of `R_g` on the infinite-dimensional space
`exInfSpace`. -/
theorem hasSum_arCanonicalReconstruct_neumann_exInf :
    let hf := isARFrameWithBounds_exInfFrame
    let hg := isWeightedBessel_exInfPerturbedFrame
    let E := arAnalysisCLM hf.isWeightedBessel - arAnalysisCLM hg
    let Sinv : exInfSpace →L[ℝ] exInfSpace := (arFrameEquiv hf).symm
    let ΔS := arFrameCLM hg - arFrameCLM hf.isWeightedBessel
    HasSum (fun n : ℕ ↦ ((-(Sinv ∘L ΔS)) ^ n) ∘L (arCanonicalReconstruct hf - Sinv ∘L E.adjoint))
      (arCanonicalReconstruct
        (isARFrameWithBounds_of_norm_arAnalysisCLM_sub_lt hf hg
          (norm_arAnalysisCLM_sub_lt_sqrt hf hg norm_arAnalysisCLM_sub_exInf_lt))) :=
  hasSum_arCanonicalReconstruct_neumann isARFrameWithBounds_exInfFrame
    isWeightedBessel_exInfPerturbedFrame norm_arAnalysisCLM_sub_exInf_lt

/-- Joint intended-domain witness instantiating the main theorems across Sections 1 and 2
simultaneously on the infinite-dimensional Hilbert space `exInfSpace`. -/
theorem exInf_joint_witness_instantiates_main_theorems (x : exInfSpace) :
    let hf := isARFrameWithBounds_exInfFrame
    let hO := isOrthogonalLevelDecomp_exInfFrame
    let hlow : ∀ k, (fun _ : ℕ ↦ (1 : ℝ)) k •
        (1 : ↥(arLevelSubspace ℝ exInfFrame exInfPartition k) →L[ℝ] _) ≤
        arLevelFrameCLM hf.isWeightedBessel exInfPartition k :=
      fun k ↦ smul_one_le_arLevelFrameCLM hf hO k
    let hhi : ∀ k, arLevelFrameCLM hf.isWeightedBessel exInfPartition k ≤
        (fun _ : ℕ ↦ (2 : ℝ)) k •
          (1 : ↥(arLevelSubspace ℝ exInfFrame exInfPartition k) →L[ℝ] _) :=
      fun k ↦ arLevelFrameCLM_le_smul_one hf hO k
    let hb : BddAbove (Set.range fun k : ℕ ↦ (1 : ℝ) / (fun _ : ℕ ↦ (1 : ℝ)) k) :=
      ⟨1, by rintro _ ⟨_, rfl⟩; norm_num⟩
    Tendsto (fun N : ℕ ↦ arTruncatedReconstruction hf hO N x) atTop (𝓝 x) ∧
      (∀ p, arFrameCLM hf.isWeightedBessel (arEigenBasis hf hO p) =
        (arEigenvalue hf p : ℝ) • arEigenBasis hf hO p) ∧
      Tendsto (arRichardsonSeq hf exInfShift x) atTop
        (𝓝 ((arSubEquiv hf exInfShift norm_arFrameEquiv_symm_comp_exInfShift_lt_one).symm x)) ∧
      ‖1 - arBlockPrecond hf hO (fun _ ↦ zero_lt_one) hlow (α := fun _ ↦ 1)
          (fun _ ↦ zero_lt_one) hb ∘L arFrameCLM hf.isWeightedBessel‖ = 0 ∧
      ‖1 - arScalarPrecond hf hO (fun _ ↦ arOptimalAlpha 1 2)
          (bddAbove_arOptimalAlpha_norm hf hO (fun _ ↦ zero_lt_one) (fun _ ↦ by norm_num) hhi) ∘L
          arFrameCLM hf.isWeightedBessel‖ = 1 / 3 ∧
      (∀ (α : ℕ → ℝ) (hα_bdd : BddAbove (Set.range fun k ↦
          ‖(α k : ℝ) • ContinuousLinearMap.id ℝ
            ↥(arLevelSubspace ℝ exInfFrame exInfPartition k)‖)),
        ‖1 - arScalarPrecond hf hO (fun _ ↦ arOptimalAlpha 1 2)
            (bddAbove_arOptimalAlpha_norm hf hO (fun _ ↦ zero_lt_one) (fun _ ↦ by norm_num) hhi) ∘L
            arFrameCLM hf.isWeightedBessel‖ ≤
          ‖1 - arScalarPrecond hf hO α hα_bdd ∘L arFrameCLM hf.isWeightedBessel‖) := by
  intro hf hO hlow hhi hb
  have hspec1 : ∀ k, ((1 : ℝ) : ℝ) ∈ spectrum ℝ (arLevelFrameCLM
      hf.isWeightedBessel exInfPartition k) := fun k ↦ by
    let u : ↥(arLevelSubspace ℝ exInfFrame exInfPartition k) :=
      ⟨exInfFrame (k, 0), mem_arLevelSubspace_of_mem rfl⟩
    have hu : u ≠ 0 := fun h ↦ by
      have h0 := congrArg (fun z : ↥(arLevelSubspace ℝ exInfFrame exInfPartition k) ↦
        ((z : exInfSpace) k) 0) h
      simp [u, exInfFrame] at h0
    exact mem_spectrum_of_eigenvector _ hu (exInf_levelFrameCLM_eigenvector k 0)
  have hspec2 : ∀ k, ((2 : ℝ) : ℝ) ∈ spectrum ℝ (arLevelFrameCLM
      hf.isWeightedBessel exInfPartition k) := fun k ↦ by
    let u : ↥(arLevelSubspace ℝ exInfFrame exInfPartition k) :=
      ⟨exInfFrame (k, 1), mem_arLevelSubspace_of_mem rfl⟩
    have hu : u ≠ 0 := fun h ↦ by
      have h0 := congrArg (fun z : ↥(arLevelSubspace ℝ exInfFrame exInfPartition k) ↦
        ((z : exInfSpace) k) 1) h
      simp [u, exInfFrame] at h0
    have heig := exInf_levelFrameCLM_eigenvector k 1
    rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] at heig
    exact mem_spectrum_of_eigenvector _ hu heig
  refine ⟨tendsto_arTruncatedReconstruction hf hO x,
    fun p ↦ arFrameCLM_arEigenBasis hf hO p,
    tendsto_arRichardsonSeq hf exInfShift norm_arFrameEquiv_symm_comp_exInfShift_lt_one x,
    norm_one_sub_arBlockPrecond_comp_arFrameCLM_one hf hO (fun _ ↦ zero_lt_one) hlow hb,
    exInf_scalarPrecond_optimal_eq,
    fun α hα_bdd ↦ norm_arScalarPrecondError_optimal_le_norm
      (A_k := fun _ ↦ (1 : ℝ)) (B_k := fun _ ↦ (2 : ℝ)) hf hO (fun _ ↦ zero_lt_one)
      (fun _ ↦ by norm_num) hlow hhi hspec1 hspec2 α hα_bdd⟩

/-- Complex (`𝕜 = ℂ`) preconditioning witness on the infinite-dimensional separable Hilbert space
`ce1Space`: `ce1Frame` (`A = 1 / 4`, `B = 9 / 4`) instantiates levelwise Loewner bounds,
block-diagonal preconditioning `arBlockPrecond`, exact unit-weight cancellation, and the scalar
minimax contraction estimate via `arScalarPrecond` over `ℂ` without manual typeclass arguments. -/
theorem ce1_preconditioning_complex_witness :
    let hf := isARFrameWithBounds_ce1Frame
    let hO := isOrthogonalLevelDecomp_ce1Frame
    let hlow : ∀ k, ((fun _ : ℕ ↦ (1 / 4 : ℝ)) k : ℂ) •
        (1 : ↥(arLevelSubspace ℂ ce1Frame ce1Partition k) →L[ℂ] _) ≤
        arLevelFrameCLM hf.isWeightedBessel ce1Partition k :=
      fun k ↦ smul_one_le_arLevelFrameCLM hf hO k
    let hhi : ∀ k, arLevelFrameCLM hf.isWeightedBessel ce1Partition k ≤
        ((fun _ : ℕ ↦ (9 / 4 : ℝ)) k : ℂ) •
          (1 : ↥(arLevelSubspace ℂ ce1Frame ce1Partition k) →L[ℂ] _) :=
      fun k ↦ arLevelFrameCLM_le_smul_one hf hO k
    let hAk_pos : ∀ _ : ℕ, (0 : ℝ) < 1 / 4 := fun _ ↦ by norm_num
    let hAB_k : ∀ _ : ℕ, (1 / 4 : ℝ) ≤ 9 / 4 := fun _ ↦ by norm_num
    let hb : BddAbove (Set.range fun k : ℕ ↦ (1 : ℝ) / (fun _ : ℕ ↦ (1 / 4 : ℝ)) k) :=
      ⟨4, by rintro _ ⟨_, rfl⟩; norm_num⟩
    let P := arBlockPrecond hf hO hAk_pos hlow (α := fun _ ↦ 1) (fun _ ↦ zero_lt_one) hb
    let hbOpt := bddAbove_arOptimalAlpha_norm (A_k := fun _ ↦ (1 / 4 : ℝ))
      (B_k := fun _ ↦ (9 / 4 : ℝ)) hf hO hAk_pos hAB_k hhi
    let D := arScalarPrecond hf hO (fun _ ↦ arOptimalAlpha (1 / 4) (9 / 4)) hbOpt
    ((1 / 4 : ℝ) : ℂ) • (1 : ce1Space →L[ℂ] ce1Space) ≤ arFrameCLM hf.isWeightedBessel ∧
      arFrameCLM hf.isWeightedBessel ≤ ((9 / 4 : ℝ) : ℂ) • (1 : ce1Space →L[ℂ] ce1Space) ∧
      ((1 : ℝ) : ℂ) • (1 : ce1Space →L[ℂ] ce1Space) ≤ P ∘L arFrameCLM hf.isWeightedBessel ∧
      P ∘L arFrameCLM hf.isWeightedBessel ≤ ((1 : ℝ) : ℂ) • (1 : ce1Space →L[ℂ] ce1Space) ∧
      ‖1 - P ∘L arFrameCLM hf.isWeightedBessel‖ = 0 ∧
      ‖1 - D ∘L arFrameCLM hf.isWeightedBessel‖ ≤
        ⨆ _k : ℕ, ((9 / 4 : ℝ) - 1 / 4) / (9 / 4 + 1 / 4) := by
  intro hf hO hlow hhi hAk_pos hAB_k hb P hbOpt D
  exact ⟨smul_one_le_arFrameCLM hf,
    arFrameCLM_le_smul_one hf,
    smul_one_le_arBlockPrecond_comp_arFrameCLM hf hO hAk_pos hlow
      (fun _ ↦ zero_lt_one) hb (fun _ ↦ le_rfl),
    arBlockPrecond_comp_arFrameCLM_le_smul_one hf hO hAk_pos hlow
      (fun _ ↦ zero_lt_one) hb (fun _ ↦ le_rfl),
    norm_one_sub_arBlockPrecond_comp_arFrameCLM_one hf hO hAk_pos hlow hb,
    norm_arScalarPrecondError_optimal_le (A_k := fun _ ↦ (1 / 4 : ℝ))
      (B_k := fun _ ↦ (9 / 4 : ℝ)) hf hO hAk_pos hAB_k hlow hhi⟩

end InfiniteDimJointWitness

end Papers.arxiv_2608_18879
