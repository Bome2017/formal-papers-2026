module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oluwatosin Babasola, Olayemi Adeyemi,
   Ron Buckmire, Daozhou Gao, Maila Hallare, Olaniyi Iyiola, Deanna Needell, Chad M. Topaz,
   Andrés R. Vindas-Meléndez, "A Discrete-Time Model of the Academic Pipeline in Mathematical
   Sciences with Constrained Hiring in the United States", arXiv:2602.12188 (v1),
   https://arxiv.org/abs/2602.12188v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12188.Defs
public import Papers.arxiv_2602_12188.VacancyDefs

/-!
# Algebraic, Topological, and Euclidean Structure on Pipeline State Spaces

This module equips the four-stage state space `Papers.arxiv_2602_12188.PipelineState` and the
reduced two-stage downstream state space `Papers.arxiv_2602_12188.DownstreamState` from Babasola
et al. (`arXiv:2602.12188v1`) with componentwise real vector space operations, product topologies,
and continuous $\mathbb{R}$-linear equivalences onto Euclidean coordinate spaces:

1. **Four-stage Euclidean state space (`PipelineState`)**:
   `Papers.arxiv_2602_12188.PipelineState` is equipped with componentwise `Zero`, `Add`, `Neg`,
   `Sub`, `SMul`, `AddCommGroup`, `Module ℝ`, and product `TopologicalSpace` instances, together
   with `PipelineState.toEuclidean : PipelineState ≃L[ℝ] EuclideanSpace ℝ (Fin 4)` identifying
   `Papers.arxiv_2602_12188.feasibleRegion` with `ODE.nonnegOrthant (Fin 4)` via
   `PipelineState.toEuclidean_mem_nonnegOrthant_iff` and relating the Euclidean coordinate sum to
   `PipelineState.totalStock` via `PipelineState.sum_toEuclidean_eq_totalStock`.
2. **Downstream two-stage Euclidean state space (`DownstreamState`)**:
   `Papers.arxiv_2602_12188.DownstreamState` is equipped with componentwise `Zero`, `Add`, `Neg`,
   `Sub`, `SMul`, `AddCommGroup`, `Module ℝ`, and product `TopologicalSpace` instances, together
   with `DownstreamState.toEuclidean : DownstreamState ≃L[ℝ] EuclideanSpace ℝ (Fin 2)` identifying
   `Papers.arxiv_2602_12188.downstreamFeasible` with `ODE.nonnegOrthant (Fin 2)` via
   `DownstreamState.toEuclidean_mem_nonnegOrthant_iff`.

## Main declarations

- `Papers.arxiv_2602_12188.PipelineState.instAddCommGroup`,
  `Papers.arxiv_2602_12188.PipelineState.instModuleReal`,
  `Papers.arxiv_2602_12188.PipelineState.instTopologicalSpace`: real vector space and product
  topology on `PipelineState`.
- `Papers.arxiv_2602_12188.PipelineState.toEuclidean`,
  `Papers.arxiv_2602_12188.PipelineState.toEuclidean_mem_nonnegOrthant_iff`,
  `Papers.arxiv_2602_12188.PipelineState.sum_toEuclidean_eq_totalStock`: continuous
  $\mathbb{R}$-linear equivalence `PipelineState ≃L[ℝ] EuclideanSpace ℝ (Fin 4)`, nonnegative
  orthant identification for `feasibleRegion`, and total stock coordinate-sum identity.
- `Papers.arxiv_2602_12188.DownstreamState.instAddCommGroup`,
  `Papers.arxiv_2602_12188.DownstreamState.instModuleReal`,
  `Papers.arxiv_2602_12188.DownstreamState.instTopologicalSpace`: real vector space and product
  topology on `DownstreamState`.
- `Papers.arxiv_2602_12188.DownstreamState.toEuclidean`,
  `Papers.arxiv_2602_12188.DownstreamState.toEuclidean_mem_nonnegOrthant_iff`: continuous
  $\mathbb{R}$-linear equivalence `DownstreamState ≃L[ℝ] EuclideanSpace ℝ (Fin 2)` and nonnegative
  orthant identification for `downstreamFeasible`.

## Source correspondence

Corresponds to `arXiv:2602.12188v1` (`main.tex`):
- Euclidean coordinate identification of the four-stage state space $\mathbb{R}^4$ and nonnegative
  feasible orthant $\Omega \subset \mathbb{R}_{\ge 0}^4$: `PipelineState.toEuclidean`,
  `PipelineState.toEuclidean_mem_nonnegOrthant_iff`, `PipelineState.sum_toEuclidean_eq_totalStock`.
- Euclidean coordinate identification of the downstream state space $\mathbb{R}^2$ and
  nonnegative feasible orthant $\mathbb{R}_{\ge 0}^2$: `DownstreamState.toEuclidean`,
  `DownstreamState.toEuclidean_mem_nonnegOrthant_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_12188

/-! ### Algebraic, Topological, and Euclidean Structure on `PipelineState` -/

namespace PipelineState

/-- Zero four-stage stock vector $(0, 0, 0, 0)$. -/
instance instZero : Zero PipelineState :=
  ⟨⟨0, 0, 0, 0⟩⟩

/-- Componentwise addition of four-stage stock vectors. -/
instance instAdd : Add PipelineState :=
  ⟨fun s₁ s₂ ↦
    ⟨s₁.undergrad + s₂.undergrad, s₁.grad + s₂.grad,
      s₁.postdoc + s₂.postdoc, s₁.faculty + s₂.faculty⟩⟩

/-- Componentwise negation of four-stage stock vectors. -/
instance instNeg : Neg PipelineState :=
  ⟨fun s ↦ ⟨-s.undergrad, -s.grad, -s.postdoc, -s.faculty⟩⟩

/-- Componentwise subtraction of four-stage stock vectors. -/
instance instSub : Sub PipelineState :=
  ⟨fun s₁ s₂ ↦
    ⟨s₁.undergrad - s₂.undergrad, s₁.grad - s₂.grad,
      s₁.postdoc - s₂.postdoc, s₁.faculty - s₂.faculty⟩⟩

/-- Scalar multiplication of four-stage stock vectors by natural numbers. -/
instance instSMulNat : SMul ℕ PipelineState :=
  ⟨fun n s ↦ ⟨n • s.undergrad, n • s.grad, n • s.postdoc, n • s.faculty⟩⟩

/-- Scalar multiplication of four-stage stock vectors by integers. -/
instance instSMulInt : SMul ℤ PipelineState :=
  ⟨fun z s ↦ ⟨z • s.undergrad, z • s.grad, z • s.postdoc, z • s.faculty⟩⟩

/-- Real scalar multiplication of four-stage stock vectors. -/
instance instSMulReal : SMul ℝ PipelineState :=
  ⟨fun c s ↦ ⟨c * s.undergrad, c * s.grad, c * s.postdoc, c * s.faculty⟩⟩

/-- Undergraduate coordinate of `(0 : PipelineState)`. -/
@[simp, grind =] theorem zero_undergrad : (0 : PipelineState).undergrad = 0 := rfl

/-- Graduate coordinate of `(0 : PipelineState)`. -/
@[simp, grind =] theorem zero_grad : (0 : PipelineState).grad = 0 := rfl

/-- Postdoctoral coordinate of `(0 : PipelineState)`. -/
@[simp, grind =] theorem zero_postdoc : (0 : PipelineState).postdoc = 0 := rfl

/-- Faculty coordinate of `(0 : PipelineState)`. -/
@[simp, grind =] theorem zero_faculty : (0 : PipelineState).faculty = 0 := rfl

/-- Undergraduate coordinate of `s₁ + s₂`. -/
@[simp, grind =]
theorem add_undergrad (s₁ s₂ : PipelineState) :
    (s₁ + s₂).undergrad = s₁.undergrad + s₂.undergrad := rfl

/-- Graduate coordinate of `s₁ + s₂`. -/
@[simp, grind =]
theorem add_grad (s₁ s₂ : PipelineState) :
    (s₁ + s₂).grad = s₁.grad + s₂.grad := rfl

/-- Postdoctoral coordinate of `s₁ + s₂`. -/
@[simp, grind =]
theorem add_postdoc (s₁ s₂ : PipelineState) :
    (s₁ + s₂).postdoc = s₁.postdoc + s₂.postdoc := rfl

/-- Faculty coordinate of `s₁ + s₂`. -/
@[simp, grind =]
theorem add_faculty (s₁ s₂ : PipelineState) :
    (s₁ + s₂).faculty = s₁.faculty + s₂.faculty := rfl

/-- Undergraduate coordinate of `-s`. -/
@[simp, grind =] theorem neg_undergrad (s : PipelineState) : (-s).undergrad = -s.undergrad := rfl

/-- Graduate coordinate of `-s`. -/
@[simp, grind =] theorem neg_grad (s : PipelineState) : (-s).grad = -s.grad := rfl

/-- Postdoctoral coordinate of `-s`. -/
@[simp, grind =] theorem neg_postdoc (s : PipelineState) : (-s).postdoc = -s.postdoc := rfl

/-- Faculty coordinate of `-s`. -/
@[simp, grind =] theorem neg_faculty (s : PipelineState) : (-s).faculty = -s.faculty := rfl

/-- Undergraduate coordinate of `s₁ - s₂`. -/
@[simp, grind =]
theorem sub_undergrad (s₁ s₂ : PipelineState) :
    (s₁ - s₂).undergrad = s₁.undergrad - s₂.undergrad := rfl

/-- Graduate coordinate of `s₁ - s₂`. -/
@[simp, grind =]
theorem sub_grad (s₁ s₂ : PipelineState) :
    (s₁ - s₂).grad = s₁.grad - s₂.grad := rfl

/-- Postdoctoral coordinate of `s₁ - s₂`. -/
@[simp, grind =]
theorem sub_postdoc (s₁ s₂ : PipelineState) :
    (s₁ - s₂).postdoc = s₁.postdoc - s₂.postdoc := rfl

/-- Faculty coordinate of `s₁ - s₂`. -/
@[simp, grind =]
theorem sub_faculty (s₁ s₂ : PipelineState) :
    (s₁ - s₂).faculty = s₁.faculty - s₂.faculty := rfl

/-- Undergraduate coordinate of `c • s`. -/
@[simp, grind =]
theorem smul_undergrad (c : ℝ) (s : PipelineState) : (c • s).undergrad = c * s.undergrad := rfl

/-- Graduate coordinate of `c • s`. -/
@[simp, grind =]
theorem smul_grad (c : ℝ) (s : PipelineState) : (c • s).grad = c * s.grad := rfl

/-- Postdoctoral coordinate of `c • s`. -/
@[simp, grind =]
theorem smul_postdoc (c : ℝ) (s : PipelineState) : (c • s).postdoc = c * s.postdoc := rfl

/-- Faculty coordinate of `c • s`. -/
@[simp, grind =]
theorem smul_faculty (c : ℝ) (s : PipelineState) : (c • s).faculty = c * s.faculty := rfl

/-- Additive commutative group structure on `PipelineState` given by componentwise operations. -/
instance instAddCommGroup : AddCommGroup PipelineState where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul n s := n • s
  nsmul_zero _ := by ext <;> exact zero_nsmul _
  nsmul_succ _ _ := by ext <;> exact succ_nsmul _ _
  zsmul z s := z • s
  zsmul_zero' _ := by ext <;> exact zero_zsmul _
  zsmul_succ' _ _ := by ext <;> exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext <;> exact SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _

/-- Real vector space structure on `PipelineState` given by componentwise scalar
multiplication. -/
instance instModuleReal : Module ℝ PipelineState where
  one_smul _ := by ext <;> exact one_mul _
  mul_smul _ _ _ := by ext <;> exact mul_assoc _ _ _
  smul_zero _ := by ext <;> exact mul_zero _
  smul_add _ _ _ := by ext <;> exact mul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_mul _ _ _
  zero_smul _ := by ext <;> exact zero_mul _

/-- Product topology on `PipelineState` induced by its four real coordinates. -/
instance instTopologicalSpace : TopologicalSpace PipelineState :=
  TopologicalSpace.induced
    (fun s : PipelineState ↦ (s.undergrad, s.grad, s.postdoc, s.faculty)) inferInstance

/-- Continuity of the `undergrad` coordinate projection on `PipelineState`. -/
theorem continuous_undergrad : Continuous undergrad :=
  continuous_fst.comp (⟨rfl⟩ : Topology.IsInducing
    (fun s : PipelineState ↦ (s.undergrad, s.grad, s.postdoc, s.faculty))).continuous

/-- Continuity of the `grad` coordinate projection on `PipelineState`. -/
theorem continuous_grad : Continuous grad :=
  (continuous_fst.comp continuous_snd).comp (⟨rfl⟩ : Topology.IsInducing
    (fun s : PipelineState ↦ (s.undergrad, s.grad, s.postdoc, s.faculty))).continuous

/-- Continuity of the `postdoc` coordinate projection on `PipelineState`. -/
theorem continuous_postdoc : Continuous postdoc :=
  (continuous_fst.comp (continuous_snd.comp continuous_snd)).comp (⟨rfl⟩ : Topology.IsInducing
    (fun s : PipelineState ↦ (s.undergrad, s.grad, s.postdoc, s.faculty))).continuous

/-- Continuity of the `faculty` coordinate projection on `PipelineState`. -/
theorem continuous_faculty : Continuous faculty :=
  (continuous_snd.comp (continuous_snd.comp continuous_snd)).comp (⟨rfl⟩ : Topology.IsInducing
    (fun s : PipelineState ↦ (s.undergrad, s.grad, s.postdoc, s.faculty))).continuous

/-- Continuous $\mathbb{R}$-linear equivalence identifying `PipelineState` with
`EuclideanSpace ℝ (Fin 4)` via $(U, G, P, F) \mapsto (U, G, P, F)$. -/
noncomputable def toEuclidean : PipelineState ≃L[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun s := WithLp.toLp 2 ![s.undergrad, s.grad, s.postdoc, s.faculty]
  map_add' s₁ s₂ := by
    ext i
    fin_cases i <;> simp
  map_smul' c s := by
    ext i
    fin_cases i <;> simp
  invFun v := ⟨v 0, v 1, v 2, v 3⟩
  left_inv s := by
    ext <;> simp
  right_inv v := by
    ext i
    fin_cases i <;> simp
  continuous_toFun := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).symm.continuous.comp ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_undergrad
    · exact continuous_grad
    · exact continuous_postdoc
    · exact continuous_faculty
  continuous_invFun := by
    rw [(⟨rfl⟩ : Topology.IsInducing
      (fun s : PipelineState ↦ (s.undergrad, s.grad, s.postdoc, s.faculty))).continuous_iff]
    refine (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 0).prodMk ?_
    refine (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 1).prodMk ?_
    exact (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 2).prodMk
      (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 3)

/-- Unfolding equation for `PipelineState.toEuclidean`. -/
theorem toEuclidean_def (s : PipelineState) :
    toEuclidean s = WithLp.toLp 2 ![s.undergrad, s.grad, s.postdoc, s.faculty] := rfl

/-- Zeroth coordinate (`0 : Fin 4`) of `PipelineState.toEuclidean s`. -/
@[simp, grind =]
theorem toEuclidean_apply_zero (s : PipelineState) : toEuclidean s 0 = s.undergrad := rfl

/-- First coordinate (`1 : Fin 4`) of `PipelineState.toEuclidean s`. -/
@[simp, grind =]
theorem toEuclidean_apply_one (s : PipelineState) : toEuclidean s 1 = s.grad := rfl

/-- Second coordinate (`2 : Fin 4`) of `PipelineState.toEuclidean s`. -/
@[simp, grind =]
theorem toEuclidean_apply_two (s : PipelineState) : toEuclidean s 2 = s.postdoc := rfl

/-- Third coordinate (`3 : Fin 4`) of `PipelineState.toEuclidean s`. -/
@[simp, grind =]
theorem toEuclidean_apply_three (s : PipelineState) : toEuclidean s 3 = s.faculty := rfl

/-- Evaluation of `PipelineState.toEuclidean.symm` on `v : EuclideanSpace ℝ (Fin 4)`. -/
@[simp, grind =]
theorem toEuclidean_symm_apply (v : EuclideanSpace ℝ (Fin 4)) :
    toEuclidean.symm v = ⟨v 0, v 1, v 2, v 3⟩ := rfl

/-- `PipelineState.toEuclidean` identifies `feasibleRegion` with the nonnegative orthant
`ODE.nonnegOrthant (Fin 4)`. -/
theorem toEuclidean_mem_nonnegOrthant_iff {s : PipelineState} :
    s.toEuclidean ∈ ODE.nonnegOrthant (Fin 4) ↔ s ∈ feasibleRegion := by
  rw [ODE.mem_nonnegOrthant_iff, mem_feasibleRegion_iff]
  constructor
  · intro h
    exact ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2, by simpa using h 3⟩
  · rintro ⟨h0, h1, h2, h3⟩ i
    fin_cases i <;> simp [h0, h1, h2, h3]

/-- The sum of Euclidean coordinates of `PipelineState.toEuclidean s` equals `s.totalStock`. -/
theorem sum_toEuclidean_eq_totalStock (s : PipelineState) :
    ∑ i : Fin 4, s.toEuclidean i = s.totalStock := by
  rw [Fin.sum_univ_four, toEuclidean_apply_zero, toEuclidean_apply_one,
    toEuclidean_apply_two, toEuclidean_apply_three, totalStock_def]

end PipelineState

/-! ### Algebraic, Topological, and Euclidean Structure on `DownstreamState` -/

namespace DownstreamState

/-- Zero downstream stock vector $(0, 0)$. -/
instance instZero : Zero DownstreamState :=
  ⟨⟨0, 0⟩⟩

/-- Componentwise addition of downstream stock vectors. -/
instance instAdd : Add DownstreamState :=
  ⟨fun d₁ d₂ ↦ ⟨d₁.postdoc + d₂.postdoc, d₁.faculty + d₂.faculty⟩⟩

/-- Componentwise negation of downstream stock vectors. -/
instance instNeg : Neg DownstreamState :=
  ⟨fun d ↦ ⟨-d.postdoc, -d.faculty⟩⟩

/-- Componentwise subtraction of downstream stock vectors. -/
instance instSub : Sub DownstreamState :=
  ⟨fun d₁ d₂ ↦ ⟨d₁.postdoc - d₂.postdoc, d₁.faculty - d₂.faculty⟩⟩

/-- Scalar multiplication of downstream stock vectors by natural numbers. -/
instance instSMulNat : SMul ℕ DownstreamState :=
  ⟨fun n d ↦ ⟨n • d.postdoc, n • d.faculty⟩⟩

/-- Scalar multiplication of downstream stock vectors by integers. -/
instance instSMulInt : SMul ℤ DownstreamState :=
  ⟨fun z d ↦ ⟨z • d.postdoc, z • d.faculty⟩⟩

/-- Real scalar multiplication of downstream stock vectors. -/
instance instSMulReal : SMul ℝ DownstreamState :=
  ⟨fun c d ↦ ⟨c * d.postdoc, c * d.faculty⟩⟩

/-- Postdoctoral coordinate of `(0 : DownstreamState)`. -/
@[simp, grind =] theorem zero_postdoc : (0 : DownstreamState).postdoc = 0 := rfl

/-- Faculty coordinate of `(0 : DownstreamState)`. -/
@[simp, grind =] theorem zero_faculty : (0 : DownstreamState).faculty = 0 := rfl

/-- Postdoctoral coordinate of `d₁ + d₂`. -/
@[simp, grind =]
theorem add_postdoc (d₁ d₂ : DownstreamState) :
    (d₁ + d₂).postdoc = d₁.postdoc + d₂.postdoc := rfl

/-- Faculty coordinate of `d₁ + d₂`. -/
@[simp, grind =]
theorem add_faculty (d₁ d₂ : DownstreamState) :
    (d₁ + d₂).faculty = d₁.faculty + d₂.faculty := rfl

/-- Postdoctoral coordinate of `-d`. -/
@[simp, grind =] theorem neg_postdoc (d : DownstreamState) : (-d).postdoc = -d.postdoc := rfl

/-- Faculty coordinate of `-d`. -/
@[simp, grind =] theorem neg_faculty (d : DownstreamState) : (-d).faculty = -d.faculty := rfl

/-- Postdoctoral coordinate of `d₁ - d₂`. -/
@[simp, grind =]
theorem sub_postdoc (d₁ d₂ : DownstreamState) :
    (d₁ - d₂).postdoc = d₁.postdoc - d₂.postdoc := rfl

/-- Faculty coordinate of `d₁ - d₂`. -/
@[simp, grind =]
theorem sub_faculty (d₁ d₂ : DownstreamState) :
    (d₁ - d₂).faculty = d₁.faculty - d₂.faculty := rfl

/-- Postdoctoral coordinate of `c • d`. -/
@[simp, grind =]
theorem smul_postdoc (c : ℝ) (d : DownstreamState) : (c • d).postdoc = c * d.postdoc := rfl

/-- Faculty coordinate of `c • d`. -/
@[simp, grind =]
theorem smul_faculty (c : ℝ) (d : DownstreamState) : (c • d).faculty = c * d.faculty := rfl

/-- Additive commutative group structure on `DownstreamState` given by componentwise operations. -/
instance instAddCommGroup : AddCommGroup DownstreamState where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul n d := n • d
  nsmul_zero _ := by ext <;> exact zero_nsmul _
  nsmul_succ _ _ := by ext <;> exact succ_nsmul _ _
  zsmul z d := z • d
  zsmul_zero' _ := by ext <;> exact zero_zsmul _
  zsmul_succ' _ _ := by ext <;> exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext <;> exact SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _

/-- Real vector space structure on `DownstreamState` given by componentwise scalar
multiplication. -/
instance instModuleReal : Module ℝ DownstreamState where
  one_smul _ := by ext <;> exact one_mul _
  mul_smul _ _ _ := by ext <;> exact mul_assoc _ _ _
  smul_zero _ := by ext <;> exact mul_zero _
  smul_add _ _ _ := by ext <;> exact mul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_mul _ _ _
  zero_smul _ := by ext <;> exact zero_mul _

/-- Product topology on `DownstreamState` induced by its two real coordinates. -/
instance instTopologicalSpace : TopologicalSpace DownstreamState :=
  TopologicalSpace.induced (fun d : DownstreamState ↦ (d.postdoc, d.faculty)) inferInstance

/-- Continuity of the `postdoc` coordinate projection on `DownstreamState`. -/
theorem continuous_postdoc : Continuous postdoc :=
  continuous_fst.comp (⟨rfl⟩ : Topology.IsInducing
    (fun d : DownstreamState ↦ (d.postdoc, d.faculty))).continuous

/-- Continuity of the `faculty` coordinate projection on `DownstreamState`. -/
theorem continuous_faculty : Continuous faculty :=
  continuous_snd.comp (⟨rfl⟩ : Topology.IsInducing
    (fun d : DownstreamState ↦ (d.postdoc, d.faculty))).continuous

/-- Continuous $\mathbb{R}$-linear equivalence identifying `DownstreamState` with
`EuclideanSpace ℝ (Fin 2)` via $(P, F) \mapsto (P, F)$. -/
noncomputable def toEuclidean : DownstreamState ≃L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun d := WithLp.toLp 2 ![d.postdoc, d.faculty]
  map_add' d₁ d₂ := by
    ext i
    fin_cases i <;> simp
  map_smul' c d := by
    ext i
    fin_cases i <;> simp
  invFun v := ⟨v 0, v 1⟩
  left_inv d := by
    ext <;> simp
  right_inv v := by
    ext i
    fin_cases i <;> simp
  continuous_toFun := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_postdoc
    · exact continuous_faculty
  continuous_invFun := by
    rw [(⟨rfl⟩ : Topology.IsInducing
      (fun d : DownstreamState ↦ (d.postdoc, d.faculty))).continuous_iff]
    exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).prodMk
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)

/-- Unfolding equation for `DownstreamState.toEuclidean`. -/
theorem toEuclidean_def (d : DownstreamState) :
    toEuclidean d = WithLp.toLp 2 ![d.postdoc, d.faculty] := rfl

/-- Zeroth coordinate (`0 : Fin 2`) of `DownstreamState.toEuclidean d`. -/
@[simp, grind =]
theorem toEuclidean_apply_zero (d : DownstreamState) : toEuclidean d 0 = d.postdoc := rfl

/-- First coordinate (`1 : Fin 2`) of `DownstreamState.toEuclidean d`. -/
@[simp, grind =]
theorem toEuclidean_apply_one (d : DownstreamState) : toEuclidean d 1 = d.faculty := rfl

/-- Evaluation of `DownstreamState.toEuclidean.symm` on `v : EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem toEuclidean_symm_apply (v : EuclideanSpace ℝ (Fin 2)) :
    toEuclidean.symm v = ⟨v 0, v 1⟩ := rfl

/-- `DownstreamState.toEuclidean` identifies `downstreamFeasible` with the nonnegative orthant
`ODE.nonnegOrthant (Fin 2)`. -/
theorem toEuclidean_mem_nonnegOrthant_iff {d : DownstreamState} :
    d.toEuclidean ∈ ODE.nonnegOrthant (Fin 2) ↔ d ∈ downstreamFeasible := by
  rw [ODE.mem_nonnegOrthant_iff, mem_downstreamFeasible_iff]
  constructor
  · intro h
    exact ⟨by simpa using h 0, by simpa using h 1⟩
  · rintro ⟨h0, h1⟩ i
    fin_cases i <;> simp [h0, h1]

end DownstreamState

end Papers.arxiv_2602_12188
