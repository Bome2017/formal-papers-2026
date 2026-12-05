module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Grigorian, "Octonionic structure
   operator and its right spectrum", arXiv:2606.08299, https://arxiv.org/abs/2606.08299v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08299.G2Decomposition
public import Papers.arxiv_2606_08299.SU3Stabilizer

/-!
# Slice Reduction, $\mathrm{SU}(3)$-Modules, and Branching Decomposition of $W$

Formalizes Section 5 of Grigorian (arXiv:2606.08299): the deformed family `opH`, right
eigenvalue reduction and $\mathrm{SU}(3)$-equivariance, concrete $\mathrm{SU}(3)$-modules
`su3Line`, `su3SixV`, `su3EightSymm`, `su3EightSkew`, `su3TwelveSymm` with `omegaEndEquiv`,
embeddings $\eta_1, \dots, \eta_4$ and $\xi_0, \dots, \xi_{27}$, the $G_2 \to \mathrm{SU}(3)$
branching laws, and the orthogonal decomposition `su3Block_isInternal` into four invariant blocks.
-/

public section
noncomputable section
namespace Papers.arxiv_2606_08299
open Module TauCeti TauCeti.CayleyDickson TauCeti.DivisionOctonionReal SpecialHolonomy
open scoped InnerProductSpace TensorProduct
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (iso : V ≃ₗᵢ[ℝ] imaginary ℝ)
omit iso in
private theorem fdV (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : FiniteDimensional ℝ V :=
  iso.symm.toLinearEquiv.finiteDimensional
omit iso in
private theorem oct_inner_smul_left (r : ℝ) (x y : octW V) : ⟪r • x, y⟫_ℝ = r * ⟪x, y⟫_ℝ :=
  real_inner_smul_left x y r
omit iso in
private theorem oct_inner_smul_right (r : ℝ) (x y : octW V) : ⟪x, r • y⟫_ℝ = r * ⟪x, y⟫_ℝ :=
  real_inner_smul_right x y r

section RightReduction
/-- The deformed real-linear family $H_{u, Q} = h - Q R_{\hat u}$ on $W$. -/
def opH (u : V) (Q : ℝ) : octW V →ₗ[ℝ] octW V := structureOp iso - Q • rightMulW V (iso u).1
theorem opH_def (u : V) (Q : ℝ) :
    opH iso u Q = structureOp iso - Q • rightMulW V (iso u).1 := by simp only [opH]
@[simp] theorem opH_apply (u : V) (Q : ℝ) (w : octW V) :
    opH iso u Q w = structureOp iso w - Q • rightMulW V (iso u).1 w := by
  simp only [opH_def, LinearMap.sub_apply, LinearMap.smul_apply]
/-- Self-adjointness criterion: $H_{u, Q}$ is self-adjoint iff $Q = 0$ when $\|u\| = 1$. -/
theorem opH_isSymmetric_iff_zero {u : V} (hu : ‖u‖ = 1) (Q : ℝ) :
    (opH iso u Q).IsSymmetric ↔ Q = 0 := by
  refine ⟨fun hs ↦ ?_, fun hQ x y ↦ by simp [hQ, structureOp_isSymmetric iso x y]⟩
  let a := tensorOfReal u; let b : octW V := (iso u).1 ⊗ₜ[ℝ] u
  have h1 := hs a b; have hhs := structureOp_isSymmetric iso a b
  have hr := rightMulW_skew_of_mem_imaginary (iso u).2 a b
  have hv : ⟪rightMulW V (iso u).1 a, b⟫_ℝ = 1 := by
    rw [rightMulW_tensorOfReal_tmul, TensorProduct.inner_tmul, ← Submodule.coe_inner,
      iso.inner_map_map, real_inner_self_eq_norm_sq, hu]; norm_num
  simp only [opH_apply, inner_sub_left, inner_sub_right, oct_inner_smul_left,
    oct_inner_smul_right, hv, show ⟪a, rightMulW V (iso u).1 b⟫_ℝ = -1 by linarith] at h1
  linarith
/-- **Proposition `prop:right-eigenvalue-reduction` (elementwise)**: for
$\lambda = \mu + Q\hat u$, $h(w) = w\lambda$ iff $H_{u, Q}(w) = \mu w$. -/
theorem opH_eq_eigenvalue_iff (u : V) (μ Q : ℝ) (w : octW V) : structureOp iso w =
    rightMulW V (μ • (1 : DivisionOctonionReal) + Q • (iso u).1) w ↔ opH iso u Q w = μ • w := by
  simp only [rightMulW_add, rightMulW_smul, rightMulW_one, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_apply, opH_apply, sub_eq_iff_eq_add]
/-- **Proposition `prop:right-eigenvalue-reduction` (kernel equality)**:
$\ker(h - R_\lambda) = \ker(H_{u, Q} - \mu\,\mathrm{id})$ for $\lambda = \mu + Q\hat u$. -/
theorem ker_structureOp_sub_rightMulW_eq (u : V) (μ Q : ℝ) : LinearMap.ker (structureOp iso -
    rightMulW V (μ • (1 : DivisionOctonionReal) + Q • (iso u).1)) =
    LinearMap.ker (opH iso u Q - μ • LinearMap.id) := by
  congr 1; simp only [rightMulW_add, rightMulW_smul, rightMulW_one, opH_def]; abel
theorem ker_structureOp_sub_rightMulW_ne_bot_iff (u : V) (μ Q : ℝ) : LinearMap.ker
    (structureOp iso - rightMulW V (μ • (1 : DivisionOctonionReal) + Q • (iso u).1)) ≠ ⊥ ↔
    LinearMap.ker (opH iso u Q - μ • LinearMap.id) ≠ ⊥ := by rw [ker_structureOp_sub_rightMulW_eq]
/-- Right multiplication by $\hat u$ commutes with the diagonal stabilizer action. -/
theorem rightMulW_imagStabilizer_comm (u : V) (g : imagStabilizer (iso u)) (w : octW V) :
    rightMulW V (iso u).1 (diagAction iso g.1 w) =
      diagAction iso g.1 (rightMulW V (iso u).1 w) := by
  rw [diagAction_rightMulW, ← (g : AlgAut).coe_restrictImag_apply,
    (mem_imagStabilizer_iff (iso u) g.1).mp g.2]
/-- **Proposition `prop:Hua-su3-equivariant`**: $H_{u, Q}$ commutes with `diagAction` of
`imagStabilizer (iso u)`. -/
theorem opH_imagStabilizer_comm (u : V) (Q : ℝ) (g : imagStabilizer (iso u)) (w : octW V) :
    opH iso u Q (diagAction iso g.1 w) = diagAction iso g.1 (opH iso u Q w) := by
  simp only [opH_apply, map_sub, map_smul, structureOp_diagAction, rightMulW_imagStabilizer_comm]
theorem opH_comp_diagAction (u : V) (Q : ℝ) (g : imagStabilizer (iso u)) : opH iso u Q ∘ₗ
    (diagAction iso g.1).toLinearMap = (diagAction iso g.1).toLinearMap ∘ₗ opH iso u Q :=
  LinearMap.ext (opH_imagStabilizer_comm iso u Q g)
end RightReduction

section SU3Modules
variable (V) in
/-- The trivial $1$-dimensional $\mathrm{SU}(3)$-module $\mathbf{1} = \mathbb{R} u \subset V$. -/
def su3Line (u : V) : Submodule ℝ V := ℝ ∙ u
theorem su3Line_def (u : V) : su3Line V u = ℝ ∙ u := by simp only [su3Line]
theorem mem_su3Line_iff {u v : V} : v ∈ su3Line V u ↔ ∃ c : ℝ, v = c • u := by
  simp only [su3Line_def, Submodule.mem_span_singleton, eq_comm]
theorem finrank_su3Line {u : V} (hu : ‖u‖ = 1) : Module.finrank ℝ (su3Line V u) = 1 :=
  finrank_span_singleton (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero))
theorem g2ActionV_self_of_mem_imagStabilizer {u : V} (g : imagStabilizer (iso u)) :
    g2ActionV iso g.1 u = u := by simp [g2ActionV_apply, (mem_imagStabilizer_iff _ _).mp g.2]
private theorem g2ActionV_inv_self {u : V} (g : imagStabilizer (iso u)) :
    (g2ActionV iso g.1).symm u = u :=
  (g2ActionV_symm iso g.1).symm ▸ g2ActionV_self_of_mem_imagStabilizer iso g⁻¹
theorem g2ActionV_eq_self_of_mem_su3Line {u : V} (g : imagStabilizer (iso u)) {x : V}
    (hx : x ∈ su3Line V u) : g2ActionV iso g.1 x = x := by
  obtain ⟨c, rfl⟩ := mem_su3Line_iff.mp hx; rw [map_smul, g2ActionV_self_of_mem_imagStabilizer]
variable (V) in
/-- The $6$-dimensional $\mathrm{SU}(3)$-module $\mathbf{6} = u^\perp \subset V$. -/
def su3SixV (u : V) : Submodule ℝ V := (ℝ ∙ u)ᗮ
theorem su3SixV_def (u : V) : su3SixV V u = (ℝ ∙ u)ᗮ := by simp only [su3SixV]
theorem mem_su3SixV_iff {u v : V} :
    v ∈ su3SixV V u ↔ ⟪u, v⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right
omit iso in
theorem finrank_su3SixV (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1) :
    Module.finrank ℝ (su3SixV V u) = 6 := by
  let _ := fdV iso; have hs := (su3Line V u).finrank_add_finrank_orthogonal
  have := finrank_su3Line hu; have := finrank_eq_seven iso
  change Module.finrank ℝ (su3Line V u) + Module.finrank ℝ (su3SixV V u) = _ at hs; omega
theorem su3Line_isOrtho_su3SixV (u : V) : su3Line V u ⟂ su3SixV V u :=
  Submodule.isOrtho_iff_inner_eq.mpr fun _ hx _ hy ↦ by
    obtain ⟨c, rfl⟩ := mem_su3Line_iff.mp hx; simp [real_inner_smul_left, mem_su3SixV_iff.mp hy]
omit iso in
theorem su3Line_sup_su3SixV (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (u : V) :
    su3Line V u ⊔ su3SixV V u = ⊤ :=
  let _ := fdV iso; Submodule.sup_orthogonal_of_hasOrthogonalProjection
theorem g2ActionV_mem_su3SixV {u : V} (g : imagStabilizer (iso u)) {x : V}
    (hx : x ∈ su3SixV V u) : g2ActionV iso g.1 x ∈ su3SixV V u := by
  simpa [mem_su3SixV_iff, g2ActionV_self_of_mem_imagStabilizer iso g,
    mem_su3SixV_iff.mp hx] using (g2ActionV iso g.1).inner_map_map u x
theorem crossEnd_mem_su3SixV (u x : V) : crossEnd iso u x ∈ su3SixV V u := by
  rw [mem_su3SixV_iff, real_inner_comm]; exact inner_crossEnd_self_left iso u x
theorem crossEnd_comp_crossEnd_of_mem_su3SixV {u : V} (hu : ‖u‖ = 1) {x : V}
    (hx : x ∈ su3SixV V u) : crossEnd iso u (crossEnd iso u x) = -x := by
  rw [crossEnd_comp_crossEnd, mem_su3SixV_iff.mp hx, zero_smul, hu]; simp
theorem g2ActionV_comm_crossEnd {u : V} (g : imagStabilizer (iso u)) (v : V) :
    g2ActionV iso g.1 (crossEnd iso u v) = crossEnd iso u (g2ActionV iso g.1 v) := by
  rw [g2ActionV_crossEnd, g2ActionV_self_of_mem_imagStabilizer]
/-- Isometric identification `su3SixV V u ≃ₗᵢ[ℝ] UnitImagPerp (iso u) _` transporting
`crossEnd iso u` to `Complex.I • _` and `g2ActionV` to `imagStabilizerAction`. -/
def su3SixEquivUnitImagPerp (u : V) (hu : ‖u‖ = 1) :
    su3SixV V u ≃ₗᵢ[ℝ] UnitImagPerp (iso u) (by rw [iso.norm_map]; exact hu) where
  toFun x := ⟨⟨iso x.1, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    (by rw [iso.inner_map_map]; exact mem_su3SixV_iff.mp x.2)⟩⟩
  invFun y := ⟨iso.symm y.val.1, mem_su3SixV_iff.mpr (by
    rw [← iso.inner_map_map, iso.apply_symm_apply]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.val.2)⟩
  left_inv x := Subtype.ext (iso.symm_apply_apply x.1)
  right_inv y := UnitImagPerp.ext (Subtype.ext (iso.apply_symm_apply y.val.1))
  map_add' _ _ := UnitImagPerp.ext (Subtype.ext (map_add iso _ _))
  map_smul' _ _ := UnitImagPerp.ext (Subtype.ext (map_smul iso _ _))
  norm_map' x := iso.norm_map x.1
@[simp] theorem su3SixEquivUnitImagPerp_apply (u : V) (hu : ‖u‖ = 1) (x : su3SixV V u) :
    ((su3SixEquivUnitImagPerp iso u hu x).val : imaginary ℝ) = iso x.1 := by
  simp only [su3SixEquivUnitImagPerp]; rfl
@[simp] theorem su3SixEquivUnitImagPerp_symm_apply (u : V) (hu : ‖u‖ = 1)
    (y : UnitImagPerp (iso u) (by rw [iso.norm_map]; exact hu)) :
    ((su3SixEquivUnitImagPerp iso u hu).symm y : V) = iso.symm y.val.1 := by
  simp only [su3SixEquivUnitImagPerp]; rfl
theorem su3SixEquivUnitImagPerp_crossEnd (u : V) (hu : ‖u‖ = 1) (x : su3SixV V u) :
    su3SixEquivUnitImagPerp iso u hu ⟨crossEnd iso u x.1, crossEnd_mem_su3SixV iso u x.1⟩ =
      Complex.I • su3SixEquivUnitImagPerp iso u hu x := by
  apply UnitImagPerp.ext; apply Subtype.ext; simp [coe_complexStruct_apply, crossEnd_apply]
theorem su3SixEquivUnitImagPerp_g2ActionV (u : V) (hu : ‖u‖ = 1) (g : imagStabilizer (iso u))
    (x : su3SixV V u) : su3SixEquivUnitImagPerp iso u hu
      ⟨g2ActionV iso g.1 x.1, g2ActionV_mem_su3SixV iso g x.2⟩ = imagStabilizerAction (iso u)
        (by rw [iso.norm_map]; exact hu) g (su3SixEquivUnitImagPerp iso u hu x) := by
  apply UnitImagPerp.ext; apply Subtype.ext; simp [g2ActionV_apply]
private theorem perp_sub {u : V} (hu : ‖u‖ = 1) (z : V) : z - ⟪u, z⟫_ℝ • u ∈ su3SixV V u := by
  simp [mem_su3SixV_iff, inner_sub_right, real_inner_smul_right, hu]
private theorem inner_J_J {u : V} (hu : ‖u‖ = 1) {x : V} (hx : x ∈ su3SixV V u) (v : V) :
    ⟪crossEnd iso u x, crossEnd iso u v⟫_ℝ = ⟪x, v⟫_ℝ := by
  rw [real_inner_comm, inner_crossEnd_skew, crossEnd_comp_crossEnd_of_mem_su3SixV iso hu hx]
  simp [real_inner_comm]
private def rOne (a b : V) : V →ₗ[ℝ] V := (innerₛₗ ℝ a).smulRight b
@[simp] private theorem rOne_apply (a b x : V) : rOne a b x = ⟪a, x⟫_ℝ • b := rfl
private theorem symm_rOne_add (a b : V) : (rOne a b + rOne b a).IsSymmetric := fun x y ↦ by
  simp only [LinearMap.add_apply, rOne_apply, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm x a, real_inner_comm x b]; ring
private theorem conjG2_rOne (g : AlgAut) (a b : V) :
    conjG2 iso g (rOne a b) = rOne (g2ActionV iso g a) (g2ActionV iso g b) := by
  ext v; simp [conjG2_apply, ← (g2ActionV iso g).inner_map_map a ((g2ActionV iso g).symm v)]
private theorem inner_tensorOfEnd_rOne (a b : V) (A : V →ₗ[ℝ] V) :
    ⟪tensorOfEnd iso (rOne a b), tensorOfEnd iso A⟫_ℝ = ⟪b, A a⟫_ℝ := by
  let e := fanoBasis.map iso.symm; rw [inner_tensorOfEnd_tensorOfEnd iso e]
  simp only [rOne_apply, real_inner_smul_left, ← real_inner_smul_right b (A (e _)), ← inner_sum]
  have hs := congrArg A (e.sum_repr' a); simp only [map_sum, map_smul] at hs
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]] at hs
  exact congrArg (⟪b, ·⟫_ℝ) hs
omit iso in
private theorem trace_comp_comm (A B : V →ₗ[ℝ] V) :
    LinearMap.trace ℝ V (A ∘ₗ B) = LinearMap.trace ℝ V (B ∘ₗ A) :=
  LinearMap.trace_mul_comm ℝ A B
private theorem inner_tensorOfEnd_symm {s : V →ₗ[ℝ] V} (hs : s.IsSymmetric) (A : V →ₗ[ℝ] V) :
    ⟪tensorOfEnd iso s, tensorOfEnd iso A⟫_ℝ = LinearMap.trace ℝ V (s ∘ₗ A) := by
  let e := fanoBasis.map iso.symm
  rw [inner_tensorOfEnd_tensorOfEnd iso e, LinearMap.trace_eq_sum_inner (s ∘ₗ A) e]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [hs _]
include iso in
private theorem trace_rOne (a b : V) : LinearMap.trace ℝ V (rOne a b) = ⟪a, b⟫_ℝ := by
  rw [← LinearMap.id_comp (rOne a b), ← inner_tensorOfEnd_symm iso LinearMap.IsSymmetric.id,
    real_inner_comm (tensorOfEnd iso _), inner_tensorOfEnd_rOne, LinearMap.id_apply,
    real_inner_comm]
private theorem inner_tensorOfEnd_crossEnd (a : V) (A : V →ₗ[ℝ] V) :
    ⟪tensorOfEnd iso (crossEnd iso a), tensorOfEnd iso A⟫_ℝ = ⟪crossContract iso A, a⟫_ℝ := by
  let e := fanoBasis.map iso.symm
  rw [inner_tensorOfEnd_tensorOfEnd iso e, inner_crossContract iso e]
private theorem conjG2_comp (g : AlgAut) (A B : V →ₗ[ℝ] V) :
    conjG2 iso g (A ∘ₗ B) = conjG2 iso g A ∘ₗ conjG2 iso g B := by
  ext v; simp only [conjG2_apply, LinearMap.comp_apply, LinearIsometryEquiv.symm_apply_apply]
private theorem conjG2_J {u : V} (g : imagStabilizer (iso u)) :
    conjG2 iso g.1 (crossEnd iso u) = crossEnd iso u := by
  rw [conjG2_crossEnd, g2ActionV_self_of_mem_imagStabilizer]
private theorem comp_J2 {u : V} (hu : ‖u‖ = 1) {s : V →ₗ[ℝ] V} (hsu : s u = 0) :
    s ∘ₗ crossEnd iso u ∘ₗ crossEnd iso u = -s := by
  ext v; simp only [LinearMap.comp_apply, LinearMap.neg_apply, crossEnd_comp_crossEnd, hu,
    one_pow, one_smul, map_sub, map_smul, hsu, smul_zero, zero_sub]
private theorem J2_comp {u : V} (hu : ‖u‖ = 1) {s : V →ₗ[ℝ] V} (hs : s.IsSymmetric)
    (hsu : s u = 0) : crossEnd iso u ∘ₗ crossEnd iso u ∘ₗ s = -s := by
  ext v; have h0 : ⟪u, s v⟫_ℝ = 0 := by rw [real_inner_comm, hs, hsu, inner_zero_right]
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, crossEnd_comp_crossEnd, h0, zero_smul, hu,
    one_pow, one_smul, zero_sub]
/-- The $8$-dimensional $\mathrm{SU}(3)$-module of traceless symmetric endomorphisms
annihilating $u$ and commuting with $J_u$. -/
def su3EightSymm (u : V) : Submodule ℝ (V →ₗ[ℝ] V) where
  carrier := {s | s ∈ symmTracelessEnd V ∧ s u = 0 ∧ s ∘ₗ crossEnd iso u = crossEnd iso u ∘ₗ s}
  zero_mem' := ⟨(symmTracelessEnd V).zero_mem, rfl, by simp⟩
  add_mem' h₁ h₂ := ⟨(symmTracelessEnd V).add_mem h₁.1 h₂.1, by simp [h₁.2.1, h₂.2.1],
    by simp [LinearMap.add_comp, LinearMap.comp_add, h₁.2.2, h₂.2.2]⟩
  smul_mem' r {_} h := ⟨(symmTracelessEnd V).smul_mem r h.1, by simp [h.2.1],
    by simp [LinearMap.smul_comp, LinearMap.comp_smul, h.2.2]⟩
theorem mem_su3EightSymm_iff (u : V) {s : V →ₗ[ℝ] V} : s ∈ su3EightSymm iso u ↔
    s ∈ symmTracelessEnd V ∧ s u = 0 ∧ s ∘ₗ crossEnd iso u = crossEnd iso u ∘ₗ s := Iff.rfl
theorem conjG2_mem_su3EightSymm {u : V} (g : imagStabilizer (iso u)) {s : V →ₗ[ℝ] V}
    (hs : s ∈ su3EightSymm iso u) : conjG2 iso g.1 s ∈ su3EightSymm iso u :=
  ⟨conjG2_mem_symmTracelessEnd iso g.1 hs.1, by simp [conjG2_apply, g2ActionV_inv_self, hs.2.1],
    by rw [← conjG2_J iso g, ← conjG2_comp, hs.2.2, conjG2_comp]⟩
private def symm8 (u x y : V) : V →ₗ[ℝ] V := (rOne x y + rOne y x) +
  (rOne (crossEnd iso u x) (crossEnd iso u y) + rOne (crossEnd iso u y) (crossEnd iso u x))
private theorem symm8_mem_su3EightSymm {u : V} (hu : ‖u‖ = 1) {x y : V} (hx : x ∈ su3SixV V u)
    (hy : y ∈ su3SixV V u) (hxy : ⟪x, y⟫_ℝ = 0) : symm8 iso u x y ∈ su3EightSymm iso u := by
  refine ⟨mem_symmTracelessEnd_iff.mpr ⟨(symm_rOne_add x y).add (symm_rOne_add _ _), by
    simp only [symm8, map_add, trace_rOne iso, inner_J_J iso hu hx, inner_J_J iso hu hy,
      real_inner_comm x y, hxy]; ring⟩, by
    simp only [symm8, LinearMap.add_apply, rOne_apply, real_inner_comm u, mem_su3SixV_iff.mp hx,
      mem_su3SixV_iff.mp hy, mem_su3SixV_iff.mp (crossEnd_mem_su3SixV _ _ _), zero_smul,
      add_zero], LinearMap.ext fun v ↦ ?_⟩
  have hxj a : ⟪a, crossEnd iso u v⟫_ℝ = -⟪crossEnd iso u a, v⟫_ℝ := by
    linarith [inner_crossEnd_skew iso u a v]
  simp only [symm8, LinearMap.comp_apply, LinearMap.add_apply, rOne_apply, map_add, map_smul,
    hxj x, hxj y, inner_J_J iso hu hx, inner_J_J iso hu hy, neg_smul, smul_neg,
    crossEnd_comp_crossEnd_of_mem_su3SixV iso hu hx,
    crossEnd_comp_crossEnd_of_mem_su3SixV iso hu hy]; module
private theorem eight_le_finrank_su3EightSymm {u : V} (hu : ‖u‖ = 1) :
    8 ≤ Module.finrank ℝ (su3EightSymm iso u) := by
  let e := su3SixEquivUnitImagPerp iso u hu; let b k : V := (e.symm (su3Basis (iso u) _ k)).1
  have hb k : b k ∈ su3SixV V u := (e.symm _).2; have hj k := crossEnd_mem_su3SixV iso u (b k)
  have ho := orthonormal_iff_ite.1 (su3Basis (iso u) (by rw [iso.norm_map]; exact hu)).orthonormal
  have hi (x y : su3SixV V u) : ⟪x.1, y.1⟫_ℝ = (⟪e x, e y⟫_ℂ).re := by
    rw [← Submodule.coe_inner, ← e.inner_map_map]; rfl
  have hbb p q : ⟪b p, b q⟫_ℝ = if p = q then 1 else 0 := by
    have h := hi ⟨b p, hb p⟩ ⟨b q, hb q⟩; simp only [b, e.apply_symm_apply, ho] at h
    rw [h]; split_ifs <;> simp
  have hbj p q : ⟪b p, crossEnd iso u (b q)⟫_ℝ = 0 := by
    have h := hi ⟨b p, hb p⟩ ⟨_, hj q⟩
    rw [su3SixEquivUnitImagPerp_crossEnd, show su3SixEquivUnitImagPerp iso u hu = e from rfl] at h
    simp only [b, e.apply_symm_apply, inner_smul_right, ho] at h; rw [h]; split_ifs <;> simp
  have hjb p q : ⟪crossEnd iso u (b p), b q⟫_ℝ = 0 := (real_inner_comm _ _).trans (hbj q p)
  have hjj p q : ⟪crossEnd iso u (b p), crossEnd iso u (b q)⟫_ℝ = if p = q then 1 else 0 :=
    (inner_J_J iso hu (hb p) _).trans (hbb p q)
  let s8 {x y : V} := symm8_mem_su3EightSymm iso hu (x := x) (y := y)
  have hd p (hp : p ≠ 2) := s8 ((su3SixV V u).sub_mem (hb p) (hb 2))
    ((su3SixV V u).add_mem (hb p) (hb 2)) (by
      rw [inner_sub_left, inner_add_right, inner_add_right, hbb, hbb, hbb, hbb]
      fin_cases p <;> simp_all)
  let vec8 : Fin 8 → su3EightSymm iso u
    | 0 => ⟨_, hd 0 (by decide)⟩ | 1 => ⟨_, hd 1 (by decide)⟩
    | 2 => ⟨_, s8 (hb 0) (hb 1) (by rw [hbb]; norm_num)⟩
    | 3 => ⟨_, s8 (hb 0) (hb 2) (by rw [hbb]; norm_num)⟩
    | 4 => ⟨_, s8 (hb 1) (hb 2) (by rw [hbb]; norm_num)⟩ | 5 => ⟨_, s8 (hb 0) (hj 1) (hbj 0 1)⟩
    | 6 => ⟨_, s8 (hb 0) (hj 2) (hbj 0 2)⟩ | 7 => ⟨_, s8 (hb 1) (hj 2) (hbj 1 2)⟩
  have hv x y v w : ⟪symm8 iso u x y v, w⟫_ℝ = ⟪x, v⟫_ℝ * ⟪y, w⟫_ℝ + ⟪y, v⟫_ℝ * ⟪x, w⟫_ℝ +
      ⟪crossEnd iso u x, v⟫_ℝ * ⟪crossEnd iso u y, w⟫_ℝ +
      ⟪crossEnd iso u y, v⟫_ℝ * ⟪crossEnd iso u x, w⟫_ℝ := by
    simp only [symm8, LinearMap.add_apply, rOne_apply, inner_add_left, real_inner_smul_left]; ring
  have hli : LinearIndependent ℝ vec8 := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    let pt : Fin 8 → V × V
      | 0 => (b 0, b 0) | 1 => (b 1, b 1) | 2 => (b 0, b 1) | 3 => (b 0, b 2)
      | 4 => (b 1, b 2) | 5 => (b 0, crossEnd iso u (b 1))
      | 6 => (b 0, crossEnd iso u (b 2)) | 7 => (b 1, crossEnd iso u (b 2))
    have hpt : ∑ j : Fin 8, c j * ⟪(vec8 j).1 (pt i).1, (pt i).2⟫_ℝ = 0 := by
      simpa [sum_inner, real_inner_smul_left] using
        congrArg (fun A : su3EightSymm iso u ↦ ⟪A.1 (pt i).1, (pt i).2⟫_ℝ) hc
    have hjjb k := crossEnd_comp_crossEnd_of_mem_su3SixV iso hu (hb k)
    fin_cases i <;> simp only [pt, Fin.sum_univ_eight, Fin.isValue, vec8, hv, map_sub, map_add,
      inner_sub_left, inner_add_left, inner_neg_left, hjjb, hbb, hjj, hbj, hjb] at hpt <;>
      simpa using hpt
  let _ := fdV iso
  simpa [finrank_span_eq_card hli] using Submodule.finrank_le (Submodule.span ℝ (Set.range vec8))
/-- The $8$-dimensional $\mathrm{SU}(3)$-module $\mathfrak{su}(u^\perp, J_u) \subset
\mathfrak{g}_2$. -/
def su3EightSkew (u : V) : Submodule ℝ (V →ₗ[ℝ] V) where
  carrier := {A | A ∈ g2SubalgebraEnd iso ∧ A u = 0}
  zero_mem' := ⟨(g2SubalgebraEnd iso).zero_mem, rfl⟩
  add_mem' h₁ h₂ := ⟨(g2SubalgebraEnd iso).add_mem h₁.1 h₂.1, by simp [h₁.2, h₂.2]⟩
  smul_mem' r {_} h := ⟨(g2SubalgebraEnd iso).smul_mem r h.1, by simp [h.2]⟩
theorem mem_su3EightSkew_iff (u : V) {A : V →ₗ[ℝ] V} :
    A ∈ su3EightSkew iso u ↔ A ∈ g2SubalgebraEnd iso ∧ A u = 0 := Iff.rfl
theorem conjG2_mem_su3EightSkew {u : V} (g : imagStabilizer (iso u)) {A : V →ₗ[ℝ] V}
    (hA : A ∈ su3EightSkew iso u) : conjG2 iso g.1 A ∈ su3EightSkew iso u :=
  ⟨conjG2_mem_g2SubalgebraEnd iso g.1 hA.1, by simp [conjG2_apply, g2ActionV_inv_self, hA.2]⟩
/-- The endomorphism $\omega_s = s \circ J_u$ (`lem:8-to-8`). -/
def omegaEnd (u : V) (s : V →ₗ[ℝ] V) : V →ₗ[ℝ] V := s ∘ₗ crossEnd iso u
theorem omegaEnd_def (u : V) (s : V →ₗ[ℝ] V) :
    omegaEnd iso u s = s ∘ₗ crossEnd iso u := by simp only [omegaEnd]
@[simp] theorem omegaEnd_apply (u : V) (s : V →ₗ[ℝ] V) (v : V) :
    omegaEnd iso u s v = s (crossEnd iso u v) := by simp only [omegaEnd_def, LinearMap.comp_apply]
theorem omegaEnd_inner (u : V) (s : V →ₗ[ℝ] V) (v₁ v₂ : V) :
    ⟪omegaEnd iso u s v₁, v₂⟫_ℝ = ⟪s (crossEnd iso u v₁), v₂⟫_ℝ := by rw [omegaEnd_apply]
theorem omegaEnd_conjG2 {u : V} (g : imagStabilizer (iso u)) (s : V →ₗ[ℝ] V) :
    omegaEnd iso u (conjG2 iso g.1 s) = conjG2 iso g.1 (omegaEnd iso u s) := by
  rw [omegaEnd_def, omegaEnd_def, ← conjG2_J iso g, ← conjG2_comp, conjG2_J]
theorem omegaEnd_comp_crossEnd {u : V} (hu : ‖u‖ = 1) {s : V →ₗ[ℝ] V}
    (hs : s ∈ su3EightSymm iso u) : omegaEnd iso u s ∘ₗ crossEnd iso u = -s := by
  rw [omegaEnd_def, LinearMap.comp_assoc, comp_J2 iso hu hs.2.1]
theorem omegaEnd_mem_su3EightSkew {u : V} (hu : ‖u‖ = 1) {s : V →ₗ[ℝ] V}
    (hs : s ∈ su3EightSymm iso u) : omegaEnd iso u s ∈ su3EightSkew iso u := by
  obtain ⟨hsym, htr0⟩ := mem_symmTracelessEnd_iff.mp hs.1
  refine ⟨(mem_g2SubalgebraEnd_iff iso).mpr ⟨mem_skewEnd_iff.mpr fun x y ↦ ?_, ?_⟩, by simp⟩
  · have hc := LinearMap.congr_fun hs.2.2 y; simp only [LinearMap.comp_apply] at hc
    rw [omegaEnd_apply, hsym, inner_crossEnd_skew, ← hc, omegaEnd_apply]
  · let _ := fdV iso; let e := fanoBasis.map iso.symm; refine ext_inner_right ℝ fun z ↦ ?_
    rw [inner_crossContract iso e, inner_zero_left]
    have hsum a : ∑ i : Fin 7, ⟪crossEnd iso a (e i), omegaEnd iso u s (e i)⟫_ℝ =
        -LinearMap.trace ℝ V (crossEnd iso a ∘ₗ s ∘ₗ crossEnd iso u) := by
      rw [← neg_eq_iff_eq_neg, ← Finset.sum_neg_distrib, LinearMap.trace_eq_sum_inner _ e]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [LinearMap.comp_apply, omegaEnd_apply]
        rw [inner_crossEnd_skew, real_inner_comm, neg_neg]
    have hcu : LinearMap.trace ℝ V (crossEnd iso u ∘ₗ s ∘ₗ crossEnd iso u) = 0 := by
      rw [← omegaEnd_def iso u s, trace_comp_comm (crossEnd iso u),
        omegaEnd_comp_crossEnd iso hu hs, map_neg, htr0, neg_zero]
    let z' := z - ⟪u, z⟫_ℝ • u
    have hzu : ⟪z', u⟫_ℝ = 0 := (real_inner_comm _ _).trans (mem_su3SixV_iff.mp (perp_sub hu z))
    have hadd : crossEnd iso z' ∘ₗ crossEnd iso u + crossEnd iso u ∘ₗ crossEnd iso z' =
        rOne z' u + rOne u z' := by
      ext v; have h4 := congrArg (· - crossEnd iso z' (crossEnd iso z' v) -
        crossEnd iso u (crossEnd iso u v)) (crossEnd_comp_crossEnd iso (z' + u) v)
      simp only [crossEnd_add_left, LinearMap.add_apply, map_add, crossEnd_comp_crossEnd,
        inner_add_left, norm_add_sq_real, hzu, mul_zero, add_zero, smul_add, add_smul,
        rOne_apply] at h4 ⊢; linear_combination (norm := module) h4
    have hca := congrArg (fun T ↦ LinearMap.trace ℝ V (T ∘ₗ s)) hadd
    rw [LinearMap.add_comp, LinearMap.add_comp, map_add, map_add,
      show rOne u z' ∘ₗ s = 0 from by ext v; simp [← hsym u v, hs.2.1], map_zero,
      show rOne z' u ∘ₗ s = rOne (s z') u from by ext v; simp [hsym z' v], trace_rOne iso,
      hsym z' u, hs.2.1, inner_zero_right, add_zero] at hca
    have hmc : LinearMap.trace ℝ V ((crossEnd iso u ∘ₗ crossEnd iso z') ∘ₗ s) =
        LinearMap.trace ℝ V ((crossEnd iso z' ∘ₗ crossEnd iso u) ∘ₗ s) := by
      rw [LinearMap.comp_assoc, trace_comp_comm (crossEnd iso u),
        LinearMap.comp_assoc, hs.2.2, ← LinearMap.comp_assoc]
    have hcz' : LinearMap.trace ℝ V (crossEnd iso z' ∘ₗ s ∘ₗ crossEnd iso u) = 0 := by
      rw [hmc, ← two_mul] at hca; rw [hs.2.2, ← LinearMap.comp_assoc]; linarith
    rw [show z = ⟪u, z⟫_ℝ • u + z' by simp [z']]
    simp only [crossEnd_add_left, crossEnd_smul_left, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_left, real_inner_smul_left, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hcu,
      hcz', neg_zero, mul_zero, add_zero]
/-- The $12$-dimensional $\mathrm{SU}(3)$-module of traceless symmetric endomorphisms
annihilating $u$ and anticommuting with $J_u$. -/
def su3TwelveSymm (u : V) : Submodule ℝ (V →ₗ[ℝ] V) where
  carrier := {s | s ∈ symmTracelessEnd V ∧ s u = 0 ∧ s ∘ₗ crossEnd iso u = -(crossEnd iso u ∘ₗ s)}
  zero_mem' := ⟨(symmTracelessEnd V).zero_mem, rfl, by simp⟩
  add_mem' h₁ h₂ := ⟨(symmTracelessEnd V).add_mem h₁.1 h₂.1, by simp [h₁.2.1, h₂.2.1],
    by simp [LinearMap.add_comp, LinearMap.comp_add, h₁.2.2, h₂.2.2]; abel⟩
  smul_mem' r {_} h := ⟨(symmTracelessEnd V).smul_mem r h.1, by simp [h.2.1],
    by simp [LinearMap.smul_comp, LinearMap.comp_smul, h.2.2]⟩
theorem mem_su3TwelveSymm_iff (u : V) {s : V →ₗ[ℝ] V} : s ∈ su3TwelveSymm iso u ↔
    s ∈ symmTracelessEnd V ∧ s u = 0 ∧ s ∘ₗ crossEnd iso u = -(crossEnd iso u ∘ₗ s) := Iff.rfl
theorem conjG2_mem_su3TwelveSymm {u : V} (g : imagStabilizer (iso u)) {s : V →ₗ[ℝ] V}
    (hs : s ∈ su3TwelveSymm iso u) : conjG2 iso g.1 s ∈ su3TwelveSymm iso u :=
  ⟨conjG2_mem_symmTracelessEnd iso g.1 hs.1, by simp [conjG2_apply, g2ActionV_inv_self, hs.2.1],
    by rw [← conjG2_J iso g, ← conjG2_comp, hs.2.2]; ext v; simp [conjG2_apply]⟩
theorem comp_crossEnd_mem_su3TwelveSymm (u : V) {s : V →ₗ[ℝ] V} (hs : s ∈ su3TwelveSymm iso u) :
    s ∘ₗ crossEnd iso u ∈ su3TwelveSymm iso u := by
  let _ := fdV iso; have hmc := trace_comp_comm s (crossEnd iso u)
  rw [neg_eq_iff_eq_neg.mp hs.2.2.symm, map_neg] at hmc
  refine ⟨mem_symmTracelessEnd_iff.mpr ⟨fun x y ↦ ?_, by linarith⟩, by simp,
    LinearMap.ext fun v ↦ by simpa using LinearMap.congr_fun hs.2.2 (crossEnd iso u v)⟩
  have hc := LinearMap.congr_fun hs.2.2 y
  simp only [LinearMap.comp_apply, LinearMap.neg_apply] at hc ⊢
  rw [(mem_symmTracelessEnd_iff.mp hs.1).1, inner_crossEnd_skew,
    show crossEnd iso u (s y) = -s (crossEnd iso u y) by rw [hc, neg_neg], inner_neg_right,
    neg_neg]
end SU3Modules

section SU3Embeddings
/-- Adapted $\mathrm{SU}(3)$-trivial vector
$\eta_1(u) = 1 \otimes u \in \mathbf{7}_{\mathrm{re}}$. -/
def eta1 (u : V) : octW V := tensorOfReal u
theorem eta1_def (u : V) : eta1 u = tensorOfReal u := by simp only [eta1]
/-- Adapted $\mathrm{SU}(3)$-trivial vector $\eta_2 \in \mathbf{1}$. -/
def eta2 : octW V := tensorOfEnd iso LinearMap.id
theorem eta2_def : eta2 iso = tensorOfEnd iso LinearMap.id := by simp only [eta2]
/-- Adapted $\mathrm{SU}(3)$-trivial vector $\eta_3(u) \in \mathbf{7}_{\mathrm{im}}$. -/
def eta3 (u : V) : octW V := tensorOfEnd iso (crossEnd iso u)
theorem eta3_def (u : V) : eta3 iso u = tensorOfEnd iso (crossEnd iso u) := by simp only [eta3]
/-- Traceless symmetric endomorphism $u \otimes u^\flat - \frac{1}{7}\mathrm{id}$. -/
def eta4End (u : V) : V →ₗ[ℝ] V := (innerₛₗ ℝ u).smulRight u - (1 / 7 : ℝ) • LinearMap.id
theorem eta4End_def (u : V) :
    eta4End u = (innerₛₗ ℝ u).smulRight u - (1 / 7 : ℝ) • LinearMap.id := by simp only [eta4End]
@[simp] theorem eta4End_apply (u v : V) : eta4End u v = ⟪u, v⟫_ℝ • u - (1 / 7 : ℝ) • v := by
  simp only [eta4End_def, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    innerₛₗ_apply_apply, LinearMap.id_apply]
/-- Adapted $\mathrm{SU}(3)$-trivial vector $\eta_4(u) \in \mathbf{27}$. -/
def eta4 (u : V) : octW V := tensorOfEnd iso (eta4End u)
theorem eta4_def (u : V) : eta4 iso u = tensorOfEnd iso (eta4End u) := by simp only [eta4]
private theorem inner_tensorOfEnd_eta4End (u : V) (A : V →ₗ[ℝ] V) :
    ⟪tensorOfEnd iso (eta4End u), tensorOfEnd iso A⟫_ℝ =
      ⟪u, A u⟫_ℝ - (1 / 7 : ℝ) * LinearMap.trace ℝ V A := by
  rw [show eta4End u = rOne u u - (1 / 7 : ℝ) • LinearMap.id from eta4End_def u, tensorOfEnd_sub,
    tensorOfEnd_smul, inner_sub_left, oct_inner_smul_left, inner_tensorOfEnd_rOne,
    inner_tensorOfEnd_symm iso LinearMap.IsSymmetric.id, LinearMap.id_comp]
theorem eta1_mem_g2Rep7Real (u : V) : eta1 u ∈ g2Rep7Real V :=
  mem_g2Rep7Real_iff.mpr ⟨u, eta1_def u⟩
theorem eta2_mem_g2Rep1 : eta2 iso ∈ g2Rep1 iso :=
  (mem_g2Rep1_iff iso).mpr ⟨1, by simp [eta2_def]⟩
theorem eta3_mem_g2Rep7Imag (u : V) : eta3 iso u ∈ g2Rep7Imag iso :=
  (mem_g2Rep7Imag_iff iso).mpr ⟨u, eta3_def iso u⟩
theorem eta4End_apply_self {u : V} (hu : ‖u‖ = 1) : eta4End u u = (6 / 7 : ℝ) • u := by
  simp only [eta4End_apply, real_inner_self_eq_norm_sq, hu, one_pow, one_smul]; module
omit iso in
theorem eta4End_mem_symmTracelessEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1) :
    eta4End u ∈ symmTracelessEnd V := by
  let _ := fdV iso; refine mem_symmTracelessEnd_iff.mpr ⟨fun x y ↦ ?_, ?_⟩
  · simp only [eta4End_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm x u, real_inner_comm y u]; ring
  · rw [show eta4End u = rOne u u - (1 / 7 : ℝ) • LinearMap.id from eta4End_def u, map_sub,
      map_smul, trace_rOne iso, LinearMap.trace_id, finrank_eq_seven iso,
      real_inner_self_eq_norm_sq, hu]; norm_num
theorem eta4_mem_g2Rep27 {u : V} (hu : ‖u‖ = 1) : eta4 iso u ∈ g2Rep27 iso :=
  (mem_g2Rep27_iff iso).mpr ⟨eta4End u, eta4End_mem_symmTracelessEnd iso hu, eta4_def iso u⟩
theorem diagAction_eta1 {u : V} (g : imagStabilizer (iso u)) : diagAction iso g.1 (eta1 u) =
    eta1 u := by rw [eta1_def, diagAction_tensorOfReal, (mem_imagStabilizer_iff _ _).mp g.2]; simp
theorem diagAction_eta2 (g : AlgAut) : diagAction iso g (eta2 iso) = eta2 iso := by
  rw [eta2_def, diagAction_tensorOfEnd_eq_conjG2, conjG2_id]
theorem diagAction_eta3 {u : V} (g : imagStabilizer (iso u)) : diagAction iso g.1 (eta3 iso u) =
    eta3 iso u := by rw [eta3_def, diagAction_tensorOfEnd_eq_conjG2, conjG2_J]
theorem diagAction_eta4 {u : V} (g : imagStabilizer (iso u)) :
    diagAction iso g.1 (eta4 iso u) = eta4 iso u := by
  rw [eta4_def, diagAction_tensorOfEnd_eq_conjG2, show eta4End u = rOne u u - (1 / 7 : ℝ) •
    LinearMap.id from eta4End_def u, conjG2_sub, conjG2_smul, conjG2_id, conjG2_rOne,
    g2ActionV_self_of_mem_imagStabilizer]
theorem norm_sq_eta1 {u : V} (hu : ‖u‖ = 1) : ‖eta1 u‖ ^ 2 = 1 := by
  rw [eta1_def, ← real_inner_self_eq_norm_sq, inner_tensorOfReal_tensorOfReal]; simp [hu]
theorem norm_sq_eta2 : ‖eta2 iso‖ ^ 2 = 7 := by
  let e := fanoBasis.map iso.symm; rw [eta2_def, norm_sq_tensorOfEnd iso e]; simp [e.orthonormal.1]
theorem norm_sq_eta3 {u : V} (hu : ‖u‖ = 1) : ‖eta3 iso u‖ ^ 2 = 6 := by
  rw [eta3_def, ← real_inner_self_eq_norm_sq, inner_tensorOfEnd_crossEnd, crossContract_crossEnd,
    real_inner_smul_left, real_inner_self_eq_norm_sq, hu]; norm_num
theorem norm_sq_eta4 {u : V} (hu : ‖u‖ = 1) : ‖eta4 iso u‖ ^ 2 = 6 / 7 := by
  have htr := (mem_symmTracelessEnd_iff.mp (eta4End_mem_symmTracelessEnd iso hu)).2
  rw [← real_inner_self_eq_norm_sq, eta4_def, inner_tensorOfEnd_eta4End, eta4End_apply_self hu,
    htr, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]; ring
theorem rightMulW_eta1 (u : V) :
    rightMulW V (iso u).1 (eta1 u) = (1 / 7 : ℝ) • eta2 iso + eta4 iso u := by
  rw [eta1_def, rightMulW_tensorOfReal, eta2_def, eta4_def, eta4End_def, ← tensorOfEnd_smul,
    ← tensorOfEnd_add]; congr 1; ext v; simp [LinearMap.smulRight_apply]
theorem rightMulW_eta2 (u : V) : rightMulW V (iso u).1 (eta2 iso) = -eta1 u + eta3 iso u := by
  rw [eta2_def, rightMulW_tensorOfEnd, eta1_def, eta3_def, LinearMap.id_apply, LinearMap.id_comp]
theorem rightMulW_eta3 {u : V} (hu : ‖u‖ = 1) :
    rightMulW V (iso u).1 (eta3 iso u) = -(6 / 7 : ℝ) • eta2 iso + eta4 iso u := by
  rw [eta3_def, rightMulW_tensorOfEnd, crossEnd_self, tensorOfReal_zero, neg_zero, zero_add,
    eta2_def, eta4_def, ← tensorOfEnd_smul, ← tensorOfEnd_add]
  congr 1; ext v; simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, eta4End_apply]; rw [crossEnd_comp_crossEnd, hu]; module
theorem rightMulW_eta4 {u : V} (hu : ‖u‖ = 1) :
    rightMulW V (iso u).1 (eta4 iso u) = -(6 / 7 : ℝ) • eta1 u - (1 / 7 : ℝ) • eta3 iso u := by
  have hcomp : eta4End u ∘ₗ crossEnd iso u = -(1 / 7 : ℝ) • crossEnd iso u := by
    ext v; simp only [LinearMap.comp_apply, eta4End_apply, LinearMap.smul_apply]
    rw [real_inner_comm (crossEnd iso u v) u, inner_crossEnd_self_left]; module
  rw [eta4_def, rightMulW_tensorOfEnd, eta4End_apply_self hu, tensorOfReal_smul, eta1_def, hcomp,
    tensorOfEnd_smul, eta3_def]; module
/-- Embedding $\xi_0(x) = 1 \otimes x \in \mathbf{7}_{\mathrm{re}}$. -/
def xi0 (x : V) : octW V := tensorOfReal x
theorem xi0_def (x : V) : xi0 x = tensorOfReal x := by simp only [xi0]
variable (V) in
/-- Linear map $\xi_0 : \mathbf{6} \to W$. -/
def xi0Six (u : V) : su3SixV V u →ₗ[ℝ] octW V := tensorOfRealLM V ∘ₗ (su3SixV V u).subtype
@[simp] theorem xi0Six_apply (u : V) (x : su3SixV V u) : xi0Six V u x = xi0 x.1 := by
  simp only [xi0Six, LinearMap.comp_apply, Submodule.coe_subtype, tensorOfRealLM_apply, xi0_def]
/-- Embedding
$\xi_7(u, x) = \mathrm{tensorOfEnd}(J_{u \times x}) \in \mathbf{7}_{\mathrm{im}}$. -/
def xi7 (u x : V) : octW V := tensorOfEnd iso (crossEnd iso (crossEnd iso u x))
theorem xi7_def (u x : V) :
    xi7 iso u x = tensorOfEnd iso (crossEnd iso (crossEnd iso u x)) := by simp only [xi7]
/-- Linear map $\xi_7 : \mathbf{6} \to W$. -/
def xi7Six (u : V) : su3SixV V u →ₗ[ℝ] octW V :=
  (tensorOfEndLM iso ∘ₗ crossEndLM iso ∘ₗ crossEnd iso u) ∘ₗ (su3SixV V u).subtype
@[simp] theorem xi7Six_apply (u : V) (x : su3SixV V u) : xi7Six iso u x = xi7 iso u x.1 := by
  simp only [xi7Six, LinearMap.comp_apply, Submodule.coe_subtype, crossEndLM_apply,
    tensorOfEndLM_apply, xi7_def]
/-- Skew endomorphism in $\mathfrak{g}_2$ defining $\xi_{14}(u, x)$. -/
def xi14End (u x : V) : V →ₗ[ℝ] V := (3 / 2 : ℝ) • ((innerₛₗ ℝ u).smulRight x -
    (innerₛₗ ℝ x).smulRight u) - (1 / 2 : ℝ) • crossEnd iso (crossEnd iso u x)
theorem xi14End_def (u x : V) : xi14End iso u x = (3 / 2 : ℝ) • ((innerₛₗ ℝ u).smulRight x -
    (innerₛₗ ℝ x).smulRight u) - (1 / 2 : ℝ) • crossEnd iso (crossEnd iso u x) := by
  simp only [xi14End]
@[simp] theorem xi14End_apply (u x v : V) : xi14End iso u x v = (3 / 2 : ℝ) • (⟪u, v⟫_ℝ • x -
    ⟪x, v⟫_ℝ • u) - (1 / 2 : ℝ) • crossEnd iso (crossEnd iso u x) v := by
  simp only [xi14End_def, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    innerₛₗ_apply_apply]
theorem xi14End_apply_self {u : V} (hu : ‖u‖ = 1) {x : V} (hx : x ∈ su3SixV V u) :
    xi14End iso u x u = x := by
  have h1 : crossEnd iso (crossEnd iso u x) u = x := by
    rw [crossEnd_swap, crossEnd_comp_crossEnd_of_mem_su3SixV iso hu hx, neg_neg]
  rw [xi14End_apply, real_inner_self_eq_norm_sq, hu, one_pow, one_smul, real_inner_comm u x,
    mem_su3SixV_iff.mp hx, zero_smul, sub_zero, h1]; module
theorem xi14End_mem_g2SubalgebraEnd (u x : V) : xi14End iso u x ∈ g2SubalgebraEnd iso := by
  refine (mem_g2SubalgebraEnd_iff iso).mpr ⟨mem_skewEnd_iff.mpr fun v₁ v₂ ↦ ?_, ?_⟩
  · simp only [xi14End_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, inner_crossEnd_skew, real_inner_comm v₂ u, real_inner_comm v₂ x,
      real_inner_comm u v₁, real_inner_comm x v₁]; ring
  · let e := fanoBasis.map iso.symm
    have hcr a b : crossContract iso (rOne a b) = crossEnd iso a b := by
      have hs : ∑ i : Fin 7, ⟪a, e i⟫_ℝ • e i = a := by simpa [real_inner_comm] using e.sum_repr' a
      rw [crossContract_eq_sum_of_basis iso e, show (∑ i : Fin 7, crossEnd iso (e i)
        (rOne a b (e i))) = (crossEndLM iso (∑ i : Fin 7, ⟪a, e i⟫_ℝ • e i)) b by
          simp [crossEndLM_apply], hs, crossEndLM_apply]
    rw [show xi14End iso u x = (3 / 2 : ℝ) • (rOne u x - rOne x u) -
      (1 / 2 : ℝ) • crossEnd iso (crossEnd iso u x) from xi14End_def iso u x]
    simp only [map_sub, map_smul, hcr, crossContract_crossEnd, crossEnd_swap iso x u,
      sub_neg_eq_add]; module
/-- Embedding $\xi_{14}(u, x) \in \mathbf{14}$. -/
def xi14 (u x : V) : octW V := tensorOfEnd iso (xi14End iso u x)
theorem xi14_def (u x : V) : xi14 iso u x = tensorOfEnd iso (xi14End iso u x) := by simp only [xi14]
private theorem inner_tensorOfEnd_xi14End (u x : V) (A : V →ₗ[ℝ] V) :
    ⟪tensorOfEnd iso (xi14End iso u x), tensorOfEnd iso A⟫_ℝ = (3 / 2 : ℝ) *
      (⟪x, A u⟫_ℝ - ⟪u, A x⟫_ℝ) - (1 / 2 : ℝ) * ⟪crossContract iso A, crossEnd iso u x⟫_ℝ := by
  rw [show xi14End iso u x = (3 / 2 : ℝ) • (rOne u x - rOne x u) -
      (1 / 2 : ℝ) • crossEnd iso (crossEnd iso u x) from xi14End_def iso u x,
    tensorOfEnd_sub, tensorOfEnd_smul, tensorOfEnd_smul, tensorOfEnd_sub, inner_sub_left,
    oct_inner_smul_left, oct_inner_smul_left, inner_sub_left, inner_tensorOfEnd_rOne,
    inner_tensorOfEnd_rOne, inner_tensorOfEnd_crossEnd]
/-- Linear map $\xi_{14} : \mathbf{6} \to W$. -/
def xi14Six (u : V) : su3SixV V u →ₗ[ℝ] octW V where
  toFun x := xi14 iso u x.1
  map_add' x y := by
    simp only [xi14_def, Submodule.coe_add, ← tensorOfEnd_add]; congr 1; ext v
    simp [xi14End_apply, inner_add_left, map_add, crossEnd_add_left]; module
  map_smul' r x := by
    simp only [xi14_def, SetLike.val_smul, RingHom.id_apply, ← tensorOfEnd_smul]; congr 1; ext v
    simp [xi14End_apply, real_inner_smul_left, crossEnd_smul_left]; module
@[simp] theorem xi14Six_apply (u : V) (x : su3SixV V u) : xi14Six iso u x = xi14 iso u x.1 := by
  simp only [xi14Six, LinearMap.coe_mk, AddHom.coe_mk]
/-- Traceless symmetric endomorphism $u \otimes x^\flat + x \otimes u^\flat$. -/
def xi27End (u x : V) : V →ₗ[ℝ] V := (innerₛₗ ℝ u).smulRight x + (innerₛₗ ℝ x).smulRight u
theorem xi27End_def (u x : V) :
    xi27End u x = (innerₛₗ ℝ u).smulRight x + (innerₛₗ ℝ x).smulRight u := by simp only [xi27End]
@[simp] theorem xi27End_apply (u x v : V) : xi27End u x v = ⟪u, v⟫_ℝ • x + ⟪x, v⟫_ℝ • u := by
  simp only [xi27End_def, LinearMap.add_apply, LinearMap.smulRight_apply, innerₛₗ_apply_apply]
theorem xi27End_apply_self {u : V} (hu : ‖u‖ = 1) {x : V} (hx : x ∈ su3SixV V u) :
    xi27End u x u = x := by
  rw [xi27End_apply, real_inner_self_eq_norm_sq, hu, one_pow, one_smul, real_inner_comm u x,
    mem_su3SixV_iff.mp hx, zero_smul, add_zero]
omit iso in
theorem xi27End_mem_symmTracelessEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u x : V}
    (hx : x ∈ su3SixV V u) : xi27End u x ∈ symmTracelessEnd V := by
  let _ := fdV iso
  refine mem_symmTracelessEnd_iff.mpr ⟨by rw [xi27End_def]; exact symm_rOne_add u x, ?_⟩
  rw [show xi27End u x = rOne u x + rOne x u from xi27End_def u x, map_add, trace_rOne iso,
    trace_rOne iso, real_inner_comm u x, mem_su3SixV_iff.mp hx, add_zero]
/-- Embedding $\xi_{27}(u, x) \in \mathbf{27}$. -/
def xi27 (u x : V) : octW V := tensorOfEnd iso (xi27End u x)
theorem xi27_def (u x : V) : xi27 iso u x = tensorOfEnd iso (xi27End u x) := by simp only [xi27]
private theorem inner_tensorOfEnd_xi27End (u x : V) (A : V →ₗ[ℝ] V) :
    ⟪tensorOfEnd iso (xi27End u x), tensorOfEnd iso A⟫_ℝ = ⟪x, A u⟫_ℝ + ⟪u, A x⟫_ℝ := by
  rw [show xi27End u x = rOne u x + rOne x u from xi27End_def u x, tensorOfEnd_add,
    inner_add_left, inner_tensorOfEnd_rOne, inner_tensorOfEnd_rOne]
/-- Linear map $\xi_{27} : \mathbf{6} \to W$. -/
def xi27Six (u : V) : su3SixV V u →ₗ[ℝ] octW V where
  toFun x := xi27 iso u x.1
  map_add' x y := by
    simp only [xi27_def, Submodule.coe_add, ← tensorOfEnd_add]; congr 1; ext v
    simp [xi27End_apply, inner_add_left]; module
  map_smul' r x := by
    simp only [xi27_def, SetLike.val_smul, RingHom.id_apply, ← tensorOfEnd_smul]; congr 1; ext v
    simp [xi27End_apply, real_inner_smul_left]; module
@[simp] theorem xi27Six_apply (u : V) (x : su3SixV V u) : xi27Six iso u x = xi27 iso u x.1 := by
  simp only [xi27Six, LinearMap.coe_mk, AddHom.coe_mk]
theorem xi0_mem_g2Rep7Real (x : V) : xi0 x ∈ g2Rep7Real V := mem_g2Rep7Real_iff.mpr ⟨x, xi0_def x⟩
theorem xi7_mem_g2Rep7Imag (u x : V) : xi7 iso u x ∈ g2Rep7Imag iso :=
  (mem_g2Rep7Imag_iff iso).mpr ⟨crossEnd iso u x, xi7_def iso u x⟩
theorem xi14_mem_g2Rep14 (u x : V) : xi14 iso u x ∈ g2Rep14 iso :=
  (mem_g2Rep14_iff iso).mpr ⟨xi14End iso u x, xi14End_mem_g2SubalgebraEnd iso u x, xi14_def ..⟩
theorem xi27_mem_g2Rep27 {u x : V} (hx : x ∈ su3SixV V u) : xi27 iso u x ∈ g2Rep27 iso :=
  (mem_g2Rep27_iff iso).mpr ⟨xi27End u x, xi27End_mem_symmTracelessEnd iso hx, xi27_def iso u x⟩
theorem diagAction_xi0 (g : AlgAut) (x : V) :
    diagAction iso g (xi0 x) = xi0 (g2ActionV iso g x) := by
  rw [xi0_def, diagAction_tensorOfReal_eq, xi0_def]
theorem diagAction_xi7 {u : V} (g : imagStabilizer (iso u)) (x : V) :
    diagAction iso g.1 (xi7 iso u x) = xi7 iso u (g2ActionV iso g.1 x) := by
  rw [xi7_def, diagAction_tensorOfEnd_eq_conjG2, conjG2_crossEnd, g2ActionV_comm_crossEnd, xi7_def]
theorem diagAction_xi14 {u : V} (g : imagStabilizer (iso u)) (x : V) :
    diagAction iso g.1 (xi14 iso u x) = xi14 iso u (g2ActionV iso g.1 x) := by
  rw [xi14_def, diagAction_tensorOfEnd_eq_conjG2, show xi14End iso u x = (3 / 2 : ℝ) •
    (rOne u x - rOne x u) - (1 / 2 : ℝ) • crossEnd iso (crossEnd iso u x) from xi14End_def ..]
  simp only [conjG2_sub, conjG2_smul, conjG2_rOne, conjG2_crossEnd,
    g2ActionV_self_of_mem_imagStabilizer, g2ActionV_crossEnd]; rfl
theorem diagAction_xi27 {u : V} (g : imagStabilizer (iso u)) (x : V) :
    diagAction iso g.1 (xi27 iso u x) = xi27 iso u (g2ActionV iso g.1 x) := by
  rw [xi27_def, diagAction_tensorOfEnd_eq_conjG2, show xi27End u x = rOne u x + rOne x u from
    xi27End_def u x, conjG2_add, conjG2_rOne, conjG2_rOne, g2ActionV_self_of_mem_imagStabilizer]
  rfl
theorem norm_sq_xi0 (x : V) : ‖xi0 x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [xi0_def, ← real_inner_self_eq_norm_sq, inner_tensorOfReal_tensorOfReal,
    real_inner_self_eq_norm_sq]
theorem norm_sq_xi7 {u : V} (hu : ‖u‖ = 1) {x : V} (hx : x ∈ su3SixV V u) :
    ‖xi7 iso u x‖ ^ 2 = 6 * ‖x‖ ^ 2 := by
  rw [xi7_def, ← real_inner_self_eq_norm_sq, inner_tensorOfEnd_crossEnd, crossContract_crossEnd,
    real_inner_smul_left, inner_J_J iso hu hx, real_inner_self_eq_norm_sq]
theorem norm_sq_xi14 {u : V} (hu : ‖u‖ = 1) {x : V} (hx : x ∈ su3SixV V u) :
    ‖xi14 iso u x‖ ^ 2 = 3 * ‖x‖ ^ 2 := by
  have h1 : ⟪u, crossEnd iso (crossEnd iso u x) x⟫_ℝ = -‖x‖ ^ 2 := by
    rw [real_inner_comm, inner_crossEnd_skew, crossEnd_swap iso _ u,
      crossEnd_comp_crossEnd_of_mem_su3SixV iso hu hx, neg_neg, real_inner_self_eq_norm_sq]
  have hcc := ((mem_g2SubalgebraEnd_iff iso).mp (xi14End_mem_g2SubalgebraEnd iso u x)).2
  rw [← real_inner_self_eq_norm_sq, xi14_def, inner_tensorOfEnd_xi14End, hcc, inner_zero_left,
    xi14End_apply_self iso hu hx, real_inner_self_eq_norm_sq]
  simp only [xi14End_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hu, mem_su3SixV_iff.mp hx, h1]; ring
theorem norm_sq_xi27 {u : V} (hu : ‖u‖ = 1) {x : V} (hx : x ∈ su3SixV V u) :
    ‖xi27 iso u x‖ ^ 2 = 2 * ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, xi27_def, inner_tensorOfEnd_xi27End, xi27End_apply_self hu hx,
    xi27End_apply, mem_su3SixV_iff.mp hx, zero_smul, zero_add, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu]; ring
private theorem injective_of_norm_sq {u : V} (c : ℝ) (hc : c ≠ 0) (f : su3SixV V u →ₗ[ℝ] octW V)
    (hf : ∀ x : su3SixV V u, ‖f x‖ ^ 2 = c * ‖x.1‖ ^ 2) : Function.Injective f :=
  (injective_iff_map_eq_zero f).mpr fun x hx ↦ Subtype.ext <| norm_eq_zero.mp <| sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (by simpa [hx] using (hf x).symm)).resolve_left hc)
theorem xi0Six_injective (u : V) : Function.Injective (xi0Six V u) :=
  injective_of_norm_sq 1 one_ne_zero _ fun x ↦ by simp [norm_sq_xi0]
theorem xi7Six_injective {u : V} (hu : ‖u‖ = 1) : Function.Injective (xi7Six iso u) :=
  injective_of_norm_sq 6 (by norm_num) _ fun x ↦ by simp [norm_sq_xi7 iso hu x.2]
theorem xi14Six_injective {u : V} (hu : ‖u‖ = 1) : Function.Injective (xi14Six iso u) :=
  injective_of_norm_sq 3 (by norm_num) _ fun x ↦ by simp [norm_sq_xi14 iso hu x.2]
theorem xi27Six_injective {u : V} (hu : ‖u‖ = 1) : Function.Injective (xi27Six iso u) :=
  injective_of_norm_sq 2 (by norm_num) _ fun x ↦ by simp [norm_sq_xi27 iso hu x.2]
private theorem rOne_uv_eq (u x : V) : rOne u x = (1 / 6 : ℝ) • crossEnd iso (crossEnd iso u x) +
    (1 / 3 : ℝ) • xi14End iso u x + (1 / 2 : ℝ) • xi27End u x := by
  ext v; simp [rOne_apply, xi14End_apply, xi27End_apply]; module
private theorem rOne_vu_eq (u x : V) : rOne x u = -(1 / 6 : ℝ) • crossEnd iso (crossEnd iso u x) -
    (1 / 3 : ℝ) • xi14End iso u x + (1 / 2 : ℝ) • xi27End u x := by
  ext v; simp [rOne_apply, xi14End_apply, xi27End_apply]; module
private theorem crossEnd_crossEnd_comp_crossEnd {u : V} (hu : ‖u‖ = 1) {x : V}
    (hx : x ∈ su3SixV V u) (v : V) : crossEnd iso (crossEnd iso u x) (crossEnd iso u v) =
    -crossEnd iso x v - ⟪u, v⟫_ℝ • crossEnd iso u x + (2 * ⟪crossEnd iso u x, v⟫_ℝ) • u := by
  set a := iso u; set b := iso x; set c := iso v
  have hba : imaginaryCross a (imaginaryCross a b) = -b := by
    rw [imaginaryCross_imaginaryCross_eq_smul_sub_smul,
      (iso.inner_map_map u x).trans (mem_su3SixV_iff.mp hx), (iso.norm_map u).trans hu]; simp
  have hsub := imaginaryCross_imaginaryCross_sub (imaginaryCross a b) a c
  rw [imaginaryCross_swap a (imaginaryCross a b), imaginaryCross_neg_left, hba,
    imaginaryCross_neg_left, neg_neg, inner_imaginaryCross_self_left, zero_smul, add_zero] at hsub
  apply iso.injective
  simp only [map_add, map_sub, map_neg, map_smul, crossEnd_apply, iso.apply_symm_apply,
    ← iso.inner_map_map u v, ← iso.inner_map_map (iso.symm (imaginaryCross (iso u) (iso x))) v]
  refine ext_inner_right ℝ fun y ↦ ?_
  have hy := congrArg (⟪·, y⟫_ℝ) hsub
  have hco := inner_imaginaryCross_imaginaryCross a (imaginaryCross a b) c y
  rw [hba, inner_neg_left, real_inner_comm (imaginaryCross c y) b,
    inner_imaginaryCross_rotate b c y, mul_comm ⟪a, y⟫_ℝ] at hco
  have hca : ⟪associatorImag (imaginaryCross a b) a c, y⟫_ℝ =
      -2 * coassociativeForm a (imaginaryCross a b) c y := by
    rw [coassociativeForm_swap_first, coassociativeForm_apply]; ring
  simp only [inner_sub_left, real_inner_smul_left, hca] at hy
  simp only [inner_add_left, inner_sub_left, inner_neg_left, real_inner_smul_left]
  change ⟪imaginaryCross (imaginaryCross a b) (imaginaryCross a c), y⟫_ℝ =
    -⟪imaginaryCross b c, y⟫_ℝ - ⟪a, c⟫_ℝ * ⟪imaginaryCross a b, y⟫_ℝ +
      2 * ⟪imaginaryCross a b, c⟫_ℝ * ⟪a, y⟫_ℝ
  linarith
private theorem crossEnd_J_comp_J {u : V} (hu : ‖u‖ = 1) {x : V} (hx : x ∈ su3SixV V u) :
    crossEnd iso (crossEnd iso u x) ∘ₗ crossEnd iso u = (1 / 2 : ℝ) •
      crossEnd iso (crossEnd iso u (crossEnd iso u x)) - xi14End iso u (crossEnd iso u x) +
      (1 / 2 : ℝ) • xi27End u (crossEnd iso u x) := by
  ext v; have hjj : crossEnd iso x v = -crossEnd iso (crossEnd iso u (crossEnd iso u x)) v := by
    rw [crossEnd_comp_crossEnd_of_mem_su3SixV iso hu hx, crossEnd_swap iso (-x) v, map_neg,
      crossEnd_swap iso v x]; simp
  rw [LinearMap.comp_apply, crossEnd_crossEnd_comp_crossEnd iso hu hx v, hjj, neg_neg,
    show crossEnd iso (crossEnd iso u (crossEnd iso u x)) v - ⟪u, v⟫_ℝ • crossEnd iso u x +
        (2 * ⟪crossEnd iso u x, v⟫_ℝ) • u = (crossEnd iso (crossEnd iso u (crossEnd iso u x)) -
      rOne u (crossEnd iso u x) + (2 : ℝ) • rOne (crossEnd iso u x) u) v by
        simp [rOne_apply, smul_smul], rOne_uv_eq iso u _, rOne_vu_eq iso u _]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]; module
theorem rightMulW_xi0 (u x : V) : rightMulW V (iso u).1 (xi0 x) =
    (1 / 6 : ℝ) • xi7 iso u x + (1 / 3 : ℝ) • xi14 iso u x + (1 / 2 : ℝ) • xi27 iso u x := by
  rw [xi0_def, rightMulW_tensorOfReal]; change tensorOfEnd iso (rOne u x) = _
  simp [rOne_uv_eq iso u x, xi7_def, xi14_def, xi27_def]
theorem rightMulW_xi7 {u : V} (hu : ‖u‖ = 1) {x : V} (hx : x ∈ su3SixV V u) :
    rightMulW V (iso u).1 (xi7 iso u x) = -xi0 x + (1 / 2 : ℝ) • xi7 iso u (crossEnd iso u x) -
      xi14 iso u (crossEnd iso u x) + (1 / 2 : ℝ) • xi27 iso u (crossEnd iso u x) := by
  have huval : crossEnd iso (crossEnd iso u x) u = x := by
    rw [crossEnd_swap, crossEnd_comp_crossEnd_of_mem_su3SixV iso hu hx, neg_neg]
  rw [xi7_def, rightMulW_tensorOfEnd, huval, xi0_def, crossEnd_J_comp_J iso hu hx]
  simp [xi7_def, xi14_def, xi27_def]; module
theorem rightMulW_xi14 {u : V} (hu : ‖u‖ = 1) {x : V} (hx : x ∈ su3SixV V u) :
    rightMulW V (iso u).1 (xi14 iso u x) = -xi0 x - (1 / 2 : ℝ) • xi7 iso u (crossEnd iso u x) +
      (1 / 2 : ℝ) • xi27 iso u (crossEnd iso u x) := by
  have h0 : (rOne u x - rOne x u) ∘ₗ crossEnd iso u = rOne (crossEnd iso u x) u := by
    ext v; simp only [LinearMap.comp_apply, LinearMap.sub_apply, rOne_apply]
    rw [real_inner_comm (crossEnd iso u v) u, inner_crossEnd_self_left, zero_smul, zero_sub,
      inner_crossEnd_skew iso u x v, neg_smul]
  have hcomp : xi14End iso u x ∘ₗ crossEnd iso u = -(1 / 2 : ℝ) •
      crossEnd iso (crossEnd iso u (crossEnd iso u x)) +
      (1 / 2 : ℝ) • xi27End u (crossEnd iso u x) := by
    rw [xi14End_def, show (innerₛₗ ℝ u).smulRight x - (innerₛₗ ℝ x).smulRight u = rOne u x -
      rOne x u from rfl, LinearMap.sub_comp, LinearMap.smul_comp, LinearMap.smul_comp, h0,
      crossEnd_J_comp_J iso hu hx, rOne_vu_eq iso u (crossEnd iso u x)]
    ext v; simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]; module
  rw [xi14_def, rightMulW_tensorOfEnd, xi14End_apply_self iso hu hx, xi0_def, hcomp]
  simp [xi7_def, xi27_def]; module
theorem rightMulW_xi27 {u : V} (hu : ‖u‖ = 1) {x : V} (hx : x ∈ su3SixV V u) :
    rightMulW V (iso u).1 (xi27 iso u x) = -xi0 x + (1 / 6 : ℝ) • xi7 iso u (crossEnd iso u x) +
      (1 / 3 : ℝ) • xi14 iso u (crossEnd iso u x) -
      (1 / 2 : ℝ) • xi27 iso u (crossEnd iso u x) := by
  have h0 : xi27End u x ∘ₗ crossEnd iso u = -rOne (crossEnd iso u x) u := by
    ext v; simp only [LinearMap.comp_apply, xi27End_apply, LinearMap.neg_apply, rOne_apply]
    rw [real_inner_comm (crossEnd iso u v) u, inner_crossEnd_self_left, zero_smul, zero_add,
      inner_crossEnd_skew iso u x v, neg_smul, neg_neg]
  rw [xi27_def, rightMulW_tensorOfEnd, xi27End_apply_self hu hx, xi0_def, h0, tensorOfEnd_neg,
    rOne_vu_eq iso u (crossEnd iso u x)]
  simp [xi7_def, xi14_def, xi27_def]; module
end SU3Embeddings

section BranchingAndBlocks
theorem finrank_su3EightSkew {u : V} (hu : ‖u‖ = 1) :
    Module.finrank ℝ (su3EightSkew iso u) = 8 := by
  let _ := fdV iso; let evU : g2SubalgebraEnd iso →ₗ[ℝ] su3SixV V u :=
    { toFun := fun A ↦ ⟨A.1 u, mem_su3SixV_iff.mpr (by
        linarith [mem_skewEnd_iff.mp ((mem_g2SubalgebraEnd_iff iso).mp A.2).1 u u,
          real_inner_comm u (A.1 u)])⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hk : (LinearMap.ker evU) ≃ₗ[ℝ] su3EightSkew iso u :=
    { toFun := fun A ↦ ⟨A.1.1, A.1.2, Subtype.ext_iff.mp A.2⟩
      invFun := fun A ↦ ⟨⟨A.1, A.2.1⟩, Subtype.ext A.2.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hdim := LinearMap.finrank_range_add_finrank_ker evU
  rw [show LinearMap.range evU = ⊤ from eq_top_iff.mpr fun x _ ↦
      ⟨⟨xi14End iso u x.1, xi14End_mem_g2SubalgebraEnd iso u x.1⟩,
        Subtype.ext (xi14End_apply_self iso hu x.2)⟩, finrank_top, finrank_su3SixV iso hu,
    hk.finrank_eq, finrank_g2SubalgebraEnd iso] at hdim; omega
private def omegaMap {u : V} (hu : ‖u‖ = 1) : su3EightSymm iso u →ₗ[ℝ] su3EightSkew iso u where
  toFun s := ⟨omegaEnd iso u s.1, omegaEnd_mem_su3EightSkew iso hu s.2⟩
  map_add' _ _ := Subtype.ext (by ext v; simp)
  map_smul' _ _ := Subtype.ext (by ext v; simp)
private theorem omegaMap_injective {u : V} (hu : ‖u‖ = 1) :
    Function.Injective (omegaMap iso hu) := fun s₁ s₂ h ↦ Subtype.ext <| by
  have h1 := congrArg (fun A : su3EightSkew iso u ↦ A.1 ∘ₗ crossEnd iso u) h
  dsimp only [omegaMap, LinearMap.coe_mk, AddHom.coe_mk] at h1
  rw [omegaEnd_comp_crossEnd iso hu s₁.2, omegaEnd_comp_crossEnd iso hu s₂.2] at h1
  exact neg_inj.mp h1
theorem finrank_su3EightSymm {u : V} (hu : ‖u‖ = 1) :
    Module.finrank ℝ (su3EightSymm iso u) = 8 := by
  let _ := fdV iso
  have := (omegaMap iso hu).finrank_le_finrank_of_injective (omegaMap_injective iso hu)
  have := eight_le_finrank_su3EightSymm iso hu; have := finrank_su3EightSkew iso hu; omega
/-- Linear equivalence `su3EightSymm iso u ≃ₗ[ℝ] su3EightSkew iso u` via `omegaEnd`. -/
def omegaEndEquiv {u : V} (hu : ‖u‖ = 1) : su3EightSymm iso u ≃ₗ[ℝ] su3EightSkew iso u :=
  let _ := fdV iso
  LinearEquiv.ofBijective (omegaMap iso hu) ⟨omegaMap_injective iso hu,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((finrank_su3EightSymm iso hu).trans (finrank_su3EightSkew iso hu).symm)).mp
      (omegaMap_injective iso hu)⟩
@[simp] theorem omegaEndEquiv_apply {u : V} (hu : ‖u‖ = 1) (s : su3EightSymm iso u) :
    (omegaEndEquiv iso hu s).1 = omegaEnd iso u s.1 := by simp only [omegaEndEquiv]; rfl
theorem omegaEndEquiv_symm_apply {u : V} (hu : ‖u‖ = 1) (A : su3EightSkew iso u) :
    ((omegaEndEquiv iso hu).symm A).1 = -(A.1 ∘ₗ crossEnd iso u) := by
  have hc := congrArg (· ∘ₗ crossEnd iso u)
    (congrArg Subtype.val ((omegaEndEquiv iso hu).apply_symm_apply A))
  rw [omegaEndEquiv_apply, omegaEnd_comp_crossEnd iso hu ((omegaEndEquiv iso hu).symm A).2] at hc
  exact neg_eq_iff_eq_neg.mp hc
theorem comp_crossEnd_mem_su3EightSymm {u : V} (hu : ‖u‖ = 1) {A : V →ₗ[ℝ] V}
    (hA : A ∈ su3EightSkew iso u) : A ∘ₗ crossEnd iso u ∈ su3EightSymm iso u := by
  have hn := ((omegaEndEquiv iso hu).symm ⟨A, hA⟩).2
  rw [omegaEndEquiv_symm_apply] at hn; simpa using (su3EightSymm iso u).neg_mem hn
theorem omegaEndEquiv_conjG2 {u : V} (hu : ‖u‖ = 1) (g : imagStabilizer (iso u))
    (s : su3EightSymm iso u) : (omegaEndEquiv iso hu
      ⟨conjG2 iso g.1 s.1, conjG2_mem_su3EightSymm iso g s.2⟩).1 =
      conjG2 iso g.1 (omegaEndEquiv iso hu s).1 := omegaEnd_conjG2 iso g s.1
/-- The $4$-dimensional $\mathrm{SU}(3)$-trivial block $\mathbf{1}^{\oplus 4} \subset W$. -/
def su3BlockOne (u : V) : Submodule ℝ (octW V) :=
  Submodule.span ℝ {eta1 u, eta2 iso, eta3 iso u, eta4 iso u}
theorem su3BlockOne_def (u : V) : su3BlockOne iso u =
    Submodule.span ℝ {eta1 u, eta2 iso, eta3 iso u, eta4 iso u} := by simp only [su3BlockOne]
/-- The $24$-dimensional $\mathrm{SU}(3)$-isotypic block $\mathbf{6}^{\oplus 4} \subset W$. -/
def su3BlockSix (u : V) : Submodule ℝ (octW V) := LinearMap.range (xi0Six V u) ⊔
  LinearMap.range (xi7Six iso u) ⊔ LinearMap.range (xi14Six iso u) ⊔
  LinearMap.range (xi27Six iso u)
theorem su3BlockSix_def (u : V) : su3BlockSix iso u = LinearMap.range (xi0Six V u) ⊔
    LinearMap.range (xi7Six iso u) ⊔ LinearMap.range (xi14Six iso u) ⊔
    LinearMap.range (xi27Six iso u) := by simp only [su3BlockSix]
/-- The $16$-dimensional $\mathrm{SU}(3)$-isotypic block $\mathbf{8}^{\oplus 2} \subset W$. -/
def su3BlockEight (u : V) : Submodule ℝ (octW V) :=
  Submodule.map (tensorOfEndLM iso) (su3EightSymm iso u ⊔ su3EightSkew iso u)
theorem su3BlockEight_def (u : V) : su3BlockEight iso u = Submodule.map (tensorOfEndLM iso)
    (su3EightSymm iso u ⊔ su3EightSkew iso u) := by simp only [su3BlockEight]
/-- The $12$-dimensional $\mathrm{SU}(3)$-irreducible block $\mathbf{12} \subset W$. -/
def su3BlockTwelve (u : V) : Submodule ℝ (octW V) :=
  Submodule.map (tensorOfEndLM iso) (su3TwelveSymm iso u)
theorem su3BlockTwelve_def (u : V) : su3BlockTwelve iso u =
    Submodule.map (tensorOfEndLM iso) (su3TwelveSymm iso u) := by simp only [su3BlockTwelve]
omit iso in
theorem isOrtho_eta1_xi0Six (u : V) : Submodule.span ℝ {eta1 u} ⟂ LinearMap.range (xi0Six V u) :=
  Submodule.isOrtho_iff_inner_eq.mpr fun _ h1 _ ⟨x, hx⟩ ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp h1
    rw [← hx, oct_inner_smul_left, xi0Six_apply, eta1_def, xi0_def,
      inner_tensorOfReal_tensorOfReal, mem_su3SixV_iff.mp x.2, mul_zero]
theorem isOrtho_eta3_xi7Six (u : V) :
    Submodule.span ℝ {eta3 iso u} ⟂ LinearMap.range (xi7Six iso u) :=
  Submodule.isOrtho_iff_inner_eq.mpr fun _ h1 _ ⟨x, hx⟩ ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp h1
    rw [← hx, oct_inner_smul_left, xi7Six_apply, eta3_def, xi7_def, inner_tensorOfEnd_crossEnd,
      crossContract_crossEnd, real_inner_smul_left, real_inner_comm u _,
      mem_su3SixV_iff.mp (crossEnd_mem_su3SixV iso u x.1), mul_zero, mul_zero]
theorem isOrtho_su3EightSkew_xi14Six (u : V) :
    Submodule.map (tensorOfEndLM iso) (su3EightSkew iso u) ⟂ LinearMap.range (xi14Six iso u) :=
  Submodule.isOrtho_iff_inner_eq.mpr fun _ ⟨A, hA, hAe⟩ _ ⟨x, hx⟩ ↦ by
    have hg := (mem_g2SubalgebraEnd_iff iso).mp hA.1
    rw [← hAe, ← hx, tensorOfEndLM_apply, xi14Six_apply, xi14_def, real_inner_comm,
      inner_tensorOfEnd_xi14End, hA.2, hg.2, inner_zero_right, inner_zero_left,
      real_inner_comm (A x.1) u, mem_skewEnd_iff.mp hg.1 x.1 u, hA.2, inner_zero_right]; ring
theorem isOrtho_eta4_xi27Six (u : V) :
    Submodule.span ℝ {eta4 iso u} ⟂ LinearMap.range (xi27Six iso u) :=
  Submodule.isOrtho_iff_inner_eq.mpr fun _ h1 _ ⟨x, hx⟩ ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp h1
    rw [← hx, oct_inner_smul_left, xi27Six_apply, xi27_def, eta4_def, inner_tensorOfEnd_eta4End,
      (mem_symmTracelessEnd_iff.mp (xi27End_mem_symmTracelessEnd iso x.2)).2, xi27End_apply,
      real_inner_comm u x.1, mem_su3SixV_iff.mp x.2, zero_smul, add_zero, inner_smul_right,
      mem_su3SixV_iff.mp x.2]; ring
theorem isOrtho_su3EightSymm_su3TwelveSymm {u : V} (hu : ‖u‖ = 1) :
    Submodule.map (tensorOfEndLM iso) (su3EightSymm iso u) ⟂ su3BlockTwelve iso u :=
  Submodule.isOrtho_iff_inner_eq.mpr fun _ ⟨s₈, h8, h8e⟩ _ ⟨s₁₂, h12, h12e⟩ ↦ by
    let _ := fdV iso; have hsym := (mem_symmTracelessEnd_iff.mp h8.1).1
    have hJ2 := J2_comp iso hu hsym h8.2.1
    have hc : (crossEnd iso u ∘ₗ s₈ ∘ₗ s₁₂) ∘ₗ crossEnd iso u = s₈ ∘ₗ s₁₂ := by
      ext v; have h1 := LinearMap.congr_fun h8.2.2 (s₁₂ v)
      have h2 := LinearMap.congr_fun h12.2.2 v; have h3 := LinearMap.congr_fun hJ2 (s₁₂ v)
      simp only [LinearMap.comp_apply, LinearMap.neg_apply] at h1 h2 h3 ⊢
      rw [h2, map_neg, map_neg, h1, h3, neg_neg]
    have hmc : LinearMap.trace ℝ V ((crossEnd iso u ∘ₗ crossEnd iso u ∘ₗ s₈) ∘ₗ s₁₂) =
        LinearMap.trace ℝ V (s₈ ∘ₗ s₁₂) :=
      (LinearMap.trace_mul_comm ℝ (crossEnd iso u) _).trans (congrArg _ hc)
    rw [hJ2, LinearMap.neg_comp, map_neg] at hmc
    rw [← h8e, ← h12e, tensorOfEndLM_apply, tensorOfEndLM_apply,
      inner_tensorOfEnd_symm iso hsym]; linarith
omit iso in
theorem g2Rep7Real_eq_sup (_iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1) :
    g2Rep7Real V = Submodule.span ℝ {eta1 u} ⊔ LinearMap.range (xi0Six V u) := by
  refine le_antisymm (fun w hw ↦ ?_) (sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    (eta1_mem_g2Rep7Real u))) (fun _ ⟨x, hx⟩ ↦ hx ▸ xi0Six_apply u x ▸ xi0_mem_g2Rep7Real x.1))
  obtain ⟨v, rfl⟩ := mem_g2Rep7Real_iff.mp hw
  rw [show v = ⟪u, v⟫_ℝ • u + (v - ⟪u, v⟫_ℝ • u) by abel, tensorOfReal_add, tensorOfReal_smul]
  exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    ⟨⟨_, perp_sub hu v⟩, by simp [xi0_def]⟩
theorem g2Rep7Imag_eq_sup {u : V} (hu : ‖u‖ = 1) :
    g2Rep7Imag iso = Submodule.span ℝ {eta3 iso u} ⊔ LinearMap.range (xi7Six iso u) := by
  refine le_antisymm (fun w hw ↦ ?_) (sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    (eta3_mem_g2Rep7Imag iso u))) (fun _ ⟨x, hx⟩ ↦ hx ▸ xi7Six_apply iso u x ▸
      xi7_mem_g2Rep7Imag iso u x.1))
  obtain ⟨v, rfl⟩ := (mem_g2Rep7Imag_iff iso).mp hw; let v' := v - ⟪u, v⟫_ℝ • u
  rw [show v = ⟪u, v⟫_ℝ • u + crossEnd iso u (-crossEnd iso u v') from by
      rw [map_neg, crossEnd_comp_crossEnd_of_mem_su3SixV iso hu (perp_sub hu v), neg_neg]; simp,
    crossEnd_add_left, crossEnd_smul_left, tensorOfEnd_add, tensorOfEnd_smul]
  exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    ⟨⟨-crossEnd iso u v', (su3SixV V u).neg_mem (crossEnd_mem_su3SixV iso u v')⟩,
      by simp [xi7_def]⟩
theorem g2Rep14_eq_sup {u : V} (hu : ‖u‖ = 1) : g2Rep14 iso =
    Submodule.map (tensorOfEndLM iso) (su3EightSkew iso u) ⊔ LinearMap.range (xi14Six iso u) := by
  refine le_antisymm (fun w hw ↦ ?_) (sup_le (Submodule.map_le_iff_le_comap.mpr fun A hA ↦
    (mem_g2Rep14_iff iso).mpr ⟨A, hA.1, by simp⟩) (fun _ ⟨x, hx⟩ ↦ hx ▸ xi14Six_apply iso u x ▸
      xi14_mem_g2Rep14 iso u x.1))
  obtain ⟨A, hA, rfl⟩ := (mem_g2Rep14_iff iso).mp hw
  have hAu : A u ∈ su3SixV V u := mem_su3SixV_iff.mpr (by
    linarith [mem_skewEnd_iff.mp ((mem_g2SubalgebraEnd_iff iso).mp hA).1 u u,
      real_inner_comm u (A u)])
  rw [show tensorOfEnd iso A = tensorOfEnd iso (A - xi14End iso u (A u)) + xi14 iso u (A u) by
    simp [xi14_def]]
  exact Submodule.add_mem_sup ⟨_, ⟨(g2SubalgebraEnd iso).sub_mem hA
    (xi14End_mem_g2SubalgebraEnd iso u (A u)), by simp [xi14End_apply_self iso hu hAu]⟩, by simp⟩
    ⟨⟨A u, hAu⟩, by simp⟩
theorem g2Rep27_eq_sup {u : V} (hu : ‖u‖ = 1) :
    g2Rep27 iso = Submodule.span ℝ {eta4 iso u} ⊔ LinearMap.range (xi27Six iso u) ⊔
      Submodule.map (tensorOfEndLM iso) (su3EightSymm iso u) ⊔ su3BlockTwelve iso u := by
  refine le_antisymm (fun w hw ↦ ?_) (sup_le (sup_le (sup_le (Submodule.span_le.mpr
    (Set.singleton_subset_iff.mpr (eta4_mem_g2Rep27 iso hu))) (fun _ ⟨x, hx⟩ ↦ hx ▸
      xi27Six_apply iso u x ▸ xi27_mem_g2Rep27 iso x.2)) (Submodule.map_le_iff_le_comap.mpr
    fun s hs ↦ (mem_g2Rep27_iff iso).mpr ⟨s, hs.1, by simp⟩)) (Submodule.map_le_iff_le_comap.mpr
    fun s hs ↦ (mem_g2Rep27_iff iso).mpr ⟨s, hs.1, by simp⟩))
  let _ := fdV iso; obtain ⟨s, hs, rfl⟩ := (mem_g2Rep27_iff iso).mp hw
  let c := (7 / 6 : ℝ) * ⟪u, s u⟫_ℝ; let x := s u - ⟪u, s u⟫_ℝ • u; have hx := perp_sub hu (s u)
  let J := crossEnd iso u; let s' := s - c • eta4End u - xi27End u x; let T := J ∘ₗ s' ∘ₗ J
  have hs' : s' ∈ symmTracelessEnd V := (symmTracelessEnd V).sub_mem ((symmTracelessEnd V).sub_mem
    hs ((symmTracelessEnd V).smul_mem c (eta4End_mem_symmTracelessEnd iso hu)))
    (xi27End_mem_symmTracelessEnd iso hx)
  obtain ⟨hsym', htr'⟩ := mem_symmTracelessEnd_iff.mp hs'
  have hs'u : s' u = 0 := by
    simp [s', eta4End_apply_self hu, xi27End_apply_self hu hx, c, x]; module
  have hs'J2 := comp_J2 iso hu hs'u
  have hTJ : T ∘ₗ J = -(J ∘ₗ s') := by
    rw [show T ∘ₗ J = J ∘ₗ (s' ∘ₗ J ∘ₗ J) from rfl, hs'J2, LinearMap.comp_neg]
  have hJT : J ∘ₗ T = -(s' ∘ₗ J) := by
    rw [show J ∘ₗ T = (J ∘ₗ J ∘ₗ s') ∘ₗ J from rfl, J2_comp iso hu hsym' hs'u, LinearMap.neg_comp]
  have hT : T ∈ symmTracelessEnd V := mem_symmTracelessEnd_iff.mpr ⟨fun a b ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, inner_crossEnd_skew, hsym' _ _,
        inner_crossEnd_skew, neg_neg]; rfl, by
      rw [show T = J ∘ₗ (s' ∘ₗ J) from rfl, trace_comp_comm J _, LinearMap.comp_assoc,
        hs'J2, map_neg, htr', neg_zero]⟩
  let s₈ := (1 / 2 : ℝ) • (s' - T); let s₁₂ := (1 / 2 : ℝ) • (s' + T)
  have hs8 : s₈ ∈ su3EightSymm iso u := ⟨(symmTracelessEnd V).smul_mem _
    ((symmTracelessEnd V).sub_mem hs' hT), by simp [s₈, T, J, hs'u], by
    rw [LinearMap.smul_comp, LinearMap.comp_smul]; congr 1
    change (s' - T) ∘ₗ J = J ∘ₗ (s' - T); rw [LinearMap.sub_comp, LinearMap.comp_sub, hTJ, hJT]
    abel⟩
  have hs12 : s₁₂ ∈ su3TwelveSymm iso u := ⟨(symmTracelessEnd V).smul_mem _
    ((symmTracelessEnd V).add_mem hs' hT), by simp [s₁₂, T, J, hs'u], by
    rw [LinearMap.smul_comp, LinearMap.comp_smul, ← smul_neg]; congr 1
    change (s' + T) ∘ₗ J = -(J ∘ₗ (s' + T)); rw [LinearMap.add_comp, LinearMap.comp_add, hTJ, hJT]
    abel⟩
  rw [show tensorOfEnd iso s = (c • eta4 iso u + xi27 iso u x) + tensorOfEnd iso s₈ +
    tensorOfEnd iso s₁₂ from by
      rw [show s = c • eta4End u + xi27End u x + s₈ + s₁₂ from by ext v; simp [s', s₈, s₁₂]; module]
      simp [eta4_def, xi27_def]]
  exact Submodule.add_mem_sup (Submodule.add_mem_sup (Submodule.add_mem_sup
    (Submodule.smul_mem _ _ (Submodule.subset_span rfl)) ⟨⟨x, hx⟩, by simp⟩)
    ⟨s₈, hs8, by simp⟩) ⟨s₁₂, hs12, by simp⟩
omit iso in
private theorem fd_octW (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : FiniteDimensional ℝ (octW V) :=
  let _ := fdV iso; Module.Finite.tensorProduct ℝ DivisionOctonionReal V
omit iso in
private theorem finrank_sup_of_isOrtho {M : Type*} [NormedAddCommGroup M]
    [InnerProductSpace ℝ M] [FiniteDimensional ℝ M] {S T : Submodule ℝ M} (h : S ⟂ T) :
    Module.finrank ℝ (S ⊔ T : Submodule ℝ M) = Module.finrank ℝ S + Module.finrank ℝ T := by
  have hs := Submodule.finrank_sup_add_finrank_inf_eq S T
  rw [show S ⊓ T = ⊥ from eq_bot_iff.mpr fun x ⟨hS, hT⟩ ↦ (inner_self_eq_zero (𝕜 := ℝ)).mp
    (Submodule.isOrtho_iff_inner_eq.mp h x hS x hT), finrank_bot, add_zero] at hs; exact hs
omit iso in
private theorem finrank_sup4 {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [FiniteDimensional ℝ M] {A B C D : Submodule ℝ M} (hab : A ⟂ B) (hac : A ⟂ C)
    (had : A ⟂ D) (hbc : B ⟂ C) (hbd : B ⟂ D) (hcd : C ⟂ D) : Module.finrank ℝ
    (A ⊔ B ⊔ C ⊔ D : Submodule ℝ M) = Module.finrank ℝ A + Module.finrank ℝ B +
      Module.finrank ℝ C + Module.finrank ℝ D := by
  rw [finrank_sup_of_isOrtho (Submodule.isOrtho_sup_left.mpr ⟨Submodule.isOrtho_sup_left.mpr
    ⟨had, hbd⟩, hcd⟩), finrank_sup_of_isOrtho (Submodule.isOrtho_sup_left.mpr ⟨hac, hbc⟩),
    finrank_sup_of_isOrtho hab]
private theorem finrank_map_tensorOfEnd (S : Submodule ℝ (V →ₗ[ℝ] V)) :
    Module.finrank ℝ (Submodule.map (tensorOfEndLM iso) S) = Module.finrank ℝ S :=
  (Submodule.equivMapOfInjective (tensorOfEndLM iso)
    (fun _ _ h ↦ tensorOfEnd_injective iso (by simpa using h)) S).symm.finrank_eq
private def g2Piece : Fin 5 → Submodule ℝ (octW V)
  | 0 => g2Rep1 iso | 1 => g2Rep7Real V | 2 => g2Rep7Imag iso
  | 3 => g2Rep14 iso | 4 => g2Rep27 iso
private theorem g2Piece_isOrtho {i j : Fin 5} (hij : i ≠ j) : g2Piece iso i ⟂ g2Piece iso j := by
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij | (exfalso; revert hlt; decide)
    | exact (isOrtho_g2Rep7Real_g2Rep1 iso).symm | exact isOrtho_g2Rep1_g2Rep7Imag iso
    | exact isOrtho_g2Rep1_g2Rep14 iso | exact isOrtho_g2Rep1_g2Rep27 iso
    | exact isOrtho_g2Rep7Real_g2Rep7Imag iso | exact isOrtho_g2Rep7Real_g2Rep14 iso
    | exact isOrtho_g2Rep7Real_g2Rep27 iso | exact isOrtho_g2Rep7Imag_g2Rep14 iso
    | exact isOrtho_g2Rep7Imag_g2Rep27 iso | exact isOrtho_g2Rep14_g2Rep27 iso
private def su3Part (u : V) : Fin 11 → Submodule ℝ (octW V)
  | 0 => Submodule.span ℝ {eta2 iso} | 1 => Submodule.span ℝ {eta1 u}
  | 2 => LinearMap.range (xi0Six V u) | 3 => Submodule.span ℝ {eta3 iso u}
  | 4 => LinearMap.range (xi7Six iso u) | 5 => LinearMap.range (xi14Six iso u)
  | 6 => Submodule.map (tensorOfEndLM iso) (su3EightSkew iso u)
  | 7 => Submodule.span ℝ {eta4 iso u} | 8 => LinearMap.range (xi27Six iso u)
  | 9 => Submodule.map (tensorOfEndLM iso) (su3EightSymm iso u) | 10 => su3BlockTwelve iso u
omit iso in
private def partG2 : Fin 11 → Fin 5
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 3 | 6 => 3 | _ => 4
private theorem su3Part_le {u : V} (hu : ‖u‖ = 1) (a : Fin 11) :
    su3Part iso u a ≤ g2Piece iso (partG2 a) := by
  fin_cases a <;> first
    | exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (by first
        | exact eta2_mem_g2Rep1 iso | exact eta1_mem_g2Rep7Real u
        | exact eta3_mem_g2Rep7Imag iso u | exact eta4_mem_g2Rep27 iso hu))
    | exact fun _ ⟨x, hx⟩ ↦ by
        simp only [← hx, xi0Six_apply, xi7Six_apply, xi14Six_apply, xi27Six_apply]
        first | exact xi0_mem_g2Rep7Real x.1 | exact xi7_mem_g2Rep7Imag iso u x.1
              | exact xi14_mem_g2Rep14 iso u x.1 | exact xi27_mem_g2Rep27 iso x.2
    | exact Submodule.map_le_iff_le_comap.mpr fun A hA ↦ by
        first | exact (mem_g2Rep14_iff iso).mpr ⟨A, hA.1, by simp⟩
              | exact (mem_g2Rep27_iff iso).mpr ⟨A, hA.1, by simp⟩
private theorem su3Part_isOrtho {u : V} (hu : ‖u‖ = 1) {a b : Fin 11} (hab : a ≠ b) :
    su3Part iso u a ⟂ su3Part iso u b := by
  by_cases hne : partG2 a ≠ partG2 b
  · exact (g2Piece_isOrtho iso hne).mono (su3Part_le iso hu a) (su3Part_le iso hu b)
  · wlog hlt : a < b generalizing a b
    · exact (this hab.symm (fun h ↦ hne h.symm) (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)).symm
    fin_cases a <;> fin_cases b <;> first
      | exact absurd rfl hab | (exfalso; revert hne; decide) | (exfalso; revert hlt; decide)
      | exact isOrtho_eta1_xi0Six u | exact isOrtho_eta3_xi7Six iso u
      | exact (isOrtho_su3EightSkew_xi14Six iso u).symm | exact isOrtho_eta4_xi27Six iso u
      | exact isOrtho_su3EightSymm_su3TwelveSymm iso hu
      | exact Submodule.isOrtho_iff_inner_eq.mpr fun _ h1 _ ⟨s, hs, hse⟩ ↦ by
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp h1
          rw [← hse, oct_inner_smul_left, tensorOfEndLM_apply, eta4_def,
            inner_tensorOfEnd_eta4End, hs.2.1, inner_zero_right,
            (mem_symmTracelessEnd_iff.mp hs.1).2]; ring
      | exact Submodule.isOrtho_iff_inner_eq.mpr fun _ ⟨x, hx⟩ _ ⟨s, hs, hse⟩ ↦ by
          rw [← hx, ← hse, xi27Six_apply, tensorOfEndLM_apply, xi27_def,
            inner_tensorOfEnd_xi27End, hs.2.1, inner_zero_right,
            ← (mem_symmTracelessEnd_iff.mp hs.1).1 u x.1, hs.2.1, inner_zero_left, add_zero]
private theorem su3BlockOne_parts (u : V) : su3BlockOne iso u =
    su3Part iso u 1 ⊔ su3Part iso u 0 ⊔ su3Part iso u 3 ⊔ su3Part iso u 7 := by
  simp only [su3BlockOne_def, Set.insert_eq, Submodule.span_union, su3Part]; ac_rfl
private theorem finrank_su3Part {u : V} (hu : ‖u‖ = 1) (a : Fin 11) (n : ℕ)
    (ha : a ≠ 10 := by decide) (hn : n = (match a with
      | 0 | 1 | 3 | 7 => 1 | 2 | 4 | 5 | 8 => 6 | _ => 8) := by decide) :
    Module.finrank ℝ (su3Part iso u a) = n := by
  subst hn; let _ := fdV iso
  have fs {v : octW V} {c : ℝ} (hc : 0 < c) (hv : ‖v‖ ^ 2 = c) :
      Module.finrank ℝ (Submodule.span ℝ {v}) = 1 :=
    finrank_span_singleton fun h0 ↦ by rw [h0, norm_zero, zero_pow two_ne_zero] at hv; linarith
  have fr {f : su3SixV V u →ₗ[ℝ] octW V} (hf : Function.Injective f) :
      Module.finrank ℝ (LinearMap.range f) = 6 :=
    (LinearMap.finrank_range_of_inj hf).trans (finrank_su3SixV iso hu)
  fin_cases a
  · exact fs (by norm_num) (norm_sq_eta2 iso)
  · exact fs one_pos (norm_sq_eta1 hu)
  · exact fr (xi0Six_injective u)
  · exact fs (by norm_num) (norm_sq_eta3 iso hu)
  · exact fr (xi7Six_injective iso hu)
  · exact fr (xi14Six_injective iso hu)
  · exact (finrank_map_tensorOfEnd iso _).trans (finrank_su3EightSkew iso hu)
  · exact fs (by norm_num) (norm_sq_eta4 iso hu)
  · exact fr (xi27Six_injective iso hu)
  · exact (finrank_map_tensorOfEnd iso _).trans (finrank_su3EightSymm iso hu)
  · exact absurd rfl ha
theorem finrank_su3TwelveSymm {u : V} (hu : ‖u‖ = 1) :
    Module.finrank ℝ (su3TwelveSymm iso u) = 12 := by
  let _ := fdV iso; let _ := fd_octW iso
  have po (a b : Fin 11) (h : a ≠ b := by decide) := su3Part_isOrtho iso hu h
  have hdim : Module.finrank ℝ (g2Rep27 iso) = Module.finrank ℝ (su3Part iso u 7) +
      Module.finrank ℝ (su3Part iso u 8) + Module.finrank ℝ (su3Part iso u 9) +
      Module.finrank ℝ (su3Part iso u 10) := by
    rw [g2Rep27_eq_sup iso hu]
    exact finrank_sup4 (po 7 8) (po 7 9) (po 7 10) (po 8 9) (po 8 10) (po 9 10)
  rw [finrank_su3Part iso hu 7 1, finrank_su3Part iso hu 8 6, finrank_su3Part iso hu 9 8,
    show su3Part iso u 10 = su3BlockTwelve iso u from rfl, finrank_g2Rep27 iso,
    su3BlockTwelve_def, finrank_map_tensorOfEnd] at hdim; omega
theorem finrank_su3BlockOne {u : V} (hu : ‖u‖ = 1) :
    Module.finrank ℝ (su3BlockOne iso u) = 4 := by
  let _ := fdV iso; let _ := fd_octW iso
  have po (a b : Fin 11) (h : a ≠ b := by decide) := su3Part_isOrtho iso hu h
  rw [su3BlockOne_parts, finrank_sup4 (po 1 0) (po 1 3) (po 1 7) (po 0 3) (po 0 7) (po 3 7),
    finrank_su3Part iso hu 1 1, finrank_su3Part iso hu 0 1, finrank_su3Part iso hu 3 1,
    finrank_su3Part iso hu 7 1]
theorem finrank_su3BlockSix {u : V} (hu : ‖u‖ = 1) :
    Module.finrank ℝ (su3BlockSix iso u) = 24 := by
  let _ := fdV iso; let _ := fd_octW iso
  have po (a b : Fin 11) (h : a ≠ b := by decide) := su3Part_isOrtho iso hu h
  have h6 : su3BlockSix iso u = su3Part iso u 2 ⊔ su3Part iso u 4 ⊔ su3Part iso u 5 ⊔
    su3Part iso u 8 := su3BlockSix_def iso u
  rw [h6, finrank_sup4 (po 2 4) (po 2 5) (po 2 8) (po 4 5) (po 4 8) (po 5 8),
    finrank_su3Part iso hu 2 6, finrank_su3Part iso hu 4 6, finrank_su3Part iso hu 5 6,
    finrank_su3Part iso hu 8 6]
theorem finrank_su3BlockEight {u : V} (hu : ‖u‖ = 1) :
    Module.finrank ℝ (su3BlockEight iso u) = 16 := by
  let _ := fdV iso; let _ := fd_octW iso
  have h8 : su3BlockEight iso u = su3Part iso u 9 ⊔ su3Part iso u 6 := by
    rw [su3BlockEight_def, Submodule.map_sup]; rfl
  rw [h8, finrank_sup_of_isOrtho (su3Part_isOrtho iso hu (by decide : (9 : Fin 11) ≠ 6)),
    finrank_su3Part iso hu 9 8, finrank_su3Part iso hu 6 8]
theorem finrank_su3BlockTwelve {u : V} (hu : ‖u‖ = 1) :
    Module.finrank ℝ (su3BlockTwelve iso u) = 12 := by
  rw [su3BlockTwelve_def, finrank_map_tensorOfEnd, finrank_su3TwelveSymm iso hu]
/-- Indexed family of the four orthogonal $\mathrm{SU}(3)$-isotypic blocks of $W$:
$\mathbf{1}^{\oplus 4}, \mathbf{6}^{\oplus 4}, \mathbf{8}^{\oplus 2}, \mathbf{12}$. -/
def su3Summand (u : V) : Fin 4 → Submodule ℝ (octW V)
  | 0 => su3BlockOne iso u | 1 => su3BlockSix iso u
  | 2 => su3BlockEight iso u | 3 => su3BlockTwelve iso u
@[simp] theorem su3Summand_zero (u : V) :
    su3Summand iso u 0 = su3BlockOne iso u := by simp only [su3Summand]
@[simp] theorem su3Summand_one (u : V) :
    su3Summand iso u 1 = su3BlockSix iso u := by simp only [su3Summand]
@[simp] theorem su3Summand_two (u : V) :
    su3Summand iso u 2 = su3BlockEight iso u := by simp only [su3Summand]
@[simp] theorem su3Summand_three (u : V) :
    su3Summand iso u 3 = su3BlockTwelve iso u := by simp only [su3Summand]
theorem su3Summand_isOrtho {u : V} (hu : ‖u‖ = 1) {i j : Fin 4} (hij : i ≠ j) :
    su3Summand iso u i ⟂ su3Summand iso u j := by
  have po (a b : Fin 11) (h : a ≠ b := by decide) := su3Part_isOrtho iso hu h
  have h1 := su3BlockOne_parts iso u
  have h6 : su3BlockSix iso u = su3Part iso u 2 ⊔ su3Part iso u 4 ⊔ su3Part iso u 5 ⊔
    su3Part iso u 8 := su3BlockSix_def iso u
  have h8 : su3BlockEight iso u = su3Part iso u 9 ⊔ su3Part iso u 6 := by
    rw [su3BlockEight_def, Submodule.map_sup]; rfl
  fin_cases i <;> fin_cases j <;> simp only [su3Summand] at hij ⊢ <;> try exact absurd rfl hij
  all_goals
    simp only [h1, h6, h8, show su3BlockTwelve iso u = su3Part iso u 10 from rfl,
      Submodule.isOrtho_sup_left, Submodule.isOrtho_sup_right]
    repeat' first | constructor | exact po _ _
theorem su3Block_sup_eq_top {u : V} (hu : ‖u‖ = 1) :
    su3BlockOne iso u ⊔ su3BlockSix iso u ⊔ su3BlockEight iso u ⊔ su3BlockTwelve iso u = ⊤ := by
  refine top_unique ?_; rw [← g2Rep_sup_eq_top iso]
  let T := su3BlockOne iso u ⊔ su3BlockSix iso u ⊔ su3BlockEight iso u ⊔ su3BlockTwelve iso u
  have h1 : su3BlockOne iso u ≤ T := le_sup_left.trans (le_sup_left.trans le_sup_left)
  have h6 : su3BlockSix iso u ≤ T := le_sup_right.trans (le_sup_left.trans le_sup_left)
  have h8 : su3BlockEight iso u ≤ T := le_sup_right.trans le_sup_left
  have he {x : octW V} (hx : x ∈ ({eta1 u, eta2 iso, eta3 iso u, eta4 iso u} : Set (octW V))) :
      Submodule.span ℝ {x} ≤ T :=
    (su3BlockOne_def iso u ▸ Submodule.span_mono (Set.singleton_subset_iff.mpr hx)).trans h1
  rw [su3BlockSix_def] at h6; rw [su3BlockEight_def, Submodule.map_sup] at h8
  rw [g2Rep1_eq_span, ← eta2_def, g2Rep7Real_eq_sup iso hu, g2Rep7Imag_eq_sup iso hu,
    g2Rep14_eq_sup iso hu, g2Rep27_eq_sup iso hu]
  exact sup_le (sup_le (sup_le (sup_le (he (by simp)) (sup_le (he (by simp))
    (le_sup_left.trans (le_sup_left.trans (le_sup_left.trans h6))))) (sup_le (he (by simp))
    (le_sup_right.trans (le_sup_left.trans (le_sup_left.trans h6))))) (sup_le
    (le_sup_right.trans h8) (le_sup_right.trans (le_sup_left.trans h6)))) (sup_le (sup_le
    (sup_le (he (by simp)) (le_sup_right.trans h6)) (le_sup_left.trans h8)) le_sup_right)
theorem su3Block_isInternal {u : V} (hu : ‖u‖ = 1) : DirectSum.IsInternal (su3Summand iso u) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_def]; intro i; rw [disjoint_iff, eq_bot_iff]; rintro x ⟨hxi, hx⟩
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp
      ((iSup₂_le fun _ hj ↦ (su3Summand_isOrtho iso hu hj.symm).symm) hx x hxi)
  · refine le_antisymm le_top ?_; rw [← su3Block_sup_eq_top iso hu]
    exact sup_le (sup_le (sup_le (le_iSup (su3Summand iso u) 0) (le_iSup (su3Summand iso u) 1))
      (le_iSup (su3Summand iso u) 2)) (le_iSup (su3Summand iso u) 3)
private theorem eta_mem_one (u : V) : eta1 u ∈ su3BlockOne iso u ∧ eta2 iso ∈ su3BlockOne iso u ∧
    eta3 iso u ∈ su3BlockOne iso u ∧ eta4 iso u ∈ su3BlockOne iso u := by
  rw [su3BlockOne_def]; refine ⟨?_, ?_, ?_, ?_⟩ <;> exact Submodule.subset_span (by simp)
private theorem xi_mem_six {u x : V} (hx : x ∈ su3SixV V u) : xi0 x ∈ su3BlockSix iso u ∧
    xi7 iso u x ∈ su3BlockSix iso u ∧ xi14 iso u x ∈ su3BlockSix iso u ∧
    xi27 iso u x ∈ su3BlockSix iso u := by
  rw [su3BlockSix_def]
  exact ⟨Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_sup_left ⟨⟨x, hx⟩, by simp⟩)),
    Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right ⟨⟨x, hx⟩, by simp⟩)),
    Submodule.mem_sup_left (Submodule.mem_sup_right ⟨⟨x, hx⟩, by simp⟩),
    Submodule.mem_sup_right ⟨⟨x, hx⟩, by simp⟩⟩
private theorem map_su3BlockOne_le (u : V) (T : octW V →ₗ[ℝ] octW V)
    (h1 : T (eta1 u) ∈ su3BlockOne iso u) (h2 : T (eta2 iso) ∈ su3BlockOne iso u)
    (h3 : T (eta3 iso u) ∈ su3BlockOne iso u) (h4 : T (eta4 iso u) ∈ su3BlockOne iso u)
    {w : octW V} (hw : w ∈ su3BlockOne iso u) : T w ∈ su3BlockOne iso u := by
  refine (show su3BlockOne iso u ≤ (su3BlockOne iso u).comap T from ?_) hw
  rw [su3BlockOne_def, Submodule.span_le]; rintro _ (rfl | rfl | rfl | rfl) <;> assumption
private theorem map_su3BlockSix_le (u : V) (T : octW V →ₗ[ℝ] octW V)
    (h0 : ∀ x : su3SixV V u, T (xi0 x.1) ∈ su3BlockSix iso u)
    (h7 : ∀ x : su3SixV V u, T (xi7 iso u x.1) ∈ su3BlockSix iso u)
    (h14 : ∀ x : su3SixV V u, T (xi14 iso u x.1) ∈ su3BlockSix iso u)
    (h27 : ∀ x : su3SixV V u, T (xi27 iso u x.1) ∈ su3BlockSix iso u)
    {w : octW V} (hw : w ∈ su3BlockSix iso u) : T w ∈ su3BlockSix iso u := by
  refine (show su3BlockSix iso u ≤ (su3BlockSix iso u).comap T from ?_) hw
  conv_lhs => rw [su3BlockSix_def]
  refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_ <;> rintro _ ⟨x, rfl⟩ <;>
    first | simpa using h0 x | simpa using h7 x | simpa using h14 x | simpa using h27 x
theorem diagAction_mem_su3BlockOne {u : V} (g : imagStabilizer (iso u)) {w : octW V}
    (hw : w ∈ su3BlockOne iso u) : diagAction iso g.1 w ∈ su3BlockOne iso u :=
  have h := eta_mem_one iso u
  map_su3BlockOne_le iso u (diagAction iso g.1).toLinearMap ((diagAction_eta1 iso g).symm ▸ h.1)
    ((diagAction_eta2 iso g.1).symm ▸ h.2.1) ((diagAction_eta3 iso g).symm ▸ h.2.2.1)
    ((diagAction_eta4 iso g).symm ▸ h.2.2.2) hw
theorem diagAction_mem_su3BlockSix {u : V} (g : imagStabilizer (iso u)) {w : octW V}
    (hw : w ∈ su3BlockSix iso u) : diagAction iso g.1 w ∈ su3BlockSix iso u :=
  have hx (x : su3SixV V u) := xi_mem_six iso (g2ActionV_mem_su3SixV iso g x.2)
  map_su3BlockSix_le iso u (diagAction iso g.1).toLinearMap
    (fun x ↦ (diagAction_xi0 iso g.1 x.1).symm ▸ (hx x).1)
    (fun x ↦ (diagAction_xi7 iso g x.1).symm ▸ (hx x).2.1)
    (fun x ↦ (diagAction_xi14 iso g x.1).symm ▸ (hx x).2.2.1)
    (fun x ↦ (diagAction_xi27 iso g x.1).symm ▸ (hx x).2.2.2) hw
theorem diagAction_mem_su3BlockEight {u : V} (g : imagStabilizer (iso u)) {w : octW V}
    (hw : w ∈ su3BlockEight iso u) : diagAction iso g.1 w ∈ su3BlockEight iso u := by
  rw [su3BlockEight_def] at hw ⊢; obtain ⟨A, hA, rfl⟩ := hw
  obtain ⟨s, hs, B, hB, rfl⟩ := Submodule.mem_sup.mp hA
  rw [tensorOfEndLM_apply, diagAction_tensorOfEnd_eq_conjG2]
  exact ⟨conjG2 iso g.1 s + conjG2 iso g.1 B, Submodule.add_mem_sup
    (conjG2_mem_su3EightSymm iso g hs) (conjG2_mem_su3EightSkew iso g hB),
    by rw [tensorOfEndLM_apply, conjG2_add]⟩
theorem diagAction_mem_su3BlockTwelve {u : V} (g : imagStabilizer (iso u)) {w : octW V}
    (hw : w ∈ su3BlockTwelve iso u) : diagAction iso g.1 w ∈ su3BlockTwelve iso u := by
  rw [su3BlockTwelve_def] at hw ⊢; obtain ⟨s, hs, rfl⟩ := hw
  rw [tensorOfEndLM_apply, diagAction_tensorOfEnd_eq_conjG2]
  exact ⟨conjG2 iso g.1 s, conjG2_mem_su3TwelveSymm iso g hs, by simp⟩
theorem diagAction_image_su3Summand {u : V} (g : imagStabilizer (iso u)) (i : Fin 4) :
    diagAction iso g.1 '' (su3Summand iso u i : Set (octW V)) = su3Summand iso u i := by
  have hm (h : imagStabilizer (iso u)) {w} (hw : w ∈ su3Summand iso u i) :
      diagAction iso h.1 w ∈ su3Summand iso u i := by
    fin_cases i <;> first
      | exact diagAction_mem_su3BlockOne iso h hw | exact diagAction_mem_su3BlockSix iso h hw
      | exact diagAction_mem_su3BlockEight iso h hw | exact diagAction_mem_su3BlockTwelve iso h hw
  refine Set.Subset.antisymm (fun _ ⟨w, hw, hw'⟩ ↦ hw' ▸ hm g hw) fun w hw ↦
    ⟨diagAction iso g⁻¹.1 w, hm g⁻¹ hw, ?_⟩
  rw [show (g⁻¹ : imagStabilizer (iso u)).1 = g.1⁻¹ from rfl, ← diagAction_symm,
    LinearIsometryEquiv.apply_symm_apply]
theorem rightMulW_mem_su3BlockOne {u : V} (hu : ‖u‖ = 1) {w : octW V}
    (hw : w ∈ su3BlockOne iso u) : rightMulW V (iso u).1 w ∈ su3BlockOne iso u := by
  have he := eta_mem_one iso u
  refine map_su3BlockOne_le iso u _ ?_ ?_ ?_ ?_ hw
  · rw [rightMulW_eta1]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ he.2.1) he.2.2.2
  · rw [rightMulW_eta2]; exact Submodule.add_mem _ (Submodule.neg_mem _ he.1) he.2.2.1
  · rw [rightMulW_eta3 iso hu]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ he.2.1) he.2.2.2
  · rw [rightMulW_eta4 iso hu]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ he.1) (Submodule.smul_mem _ _ he.2.2.1)
theorem rightMulW_mem_su3BlockSix {u : V} (hu : ‖u‖ = 1) {w : octW V}
    (hw : w ∈ su3BlockSix iso u) : rightMulW V (iso u).1 w ∈ su3BlockSix iso u := by
  let B := su3BlockSix iso u; have m (x : su3SixV V u) := xi_mem_six iso x.2
  have mJ (x : su3SixV V u) := xi_mem_six iso (crossEnd_mem_su3SixV iso u x.1)
  refine map_su3BlockSix_le iso u (rightMulW V (iso u).1) ?_ ?_ ?_ ?_ hw
  · intro x; rw [rightMulW_xi0]; exact B.add_mem
      (B.add_mem (B.smul_mem _ (m x).2.1) (B.smul_mem _ (m x).2.2.1)) (B.smul_mem _ (m x).2.2.2)
  · intro x; rw [rightMulW_xi7 iso hu x.2]; exact B.add_mem
      (B.sub_mem (B.add_mem (B.neg_mem (m x).1) (B.smul_mem _ (mJ x).2.1)) (mJ x).2.2.1)
      (B.smul_mem _ (mJ x).2.2.2)
  · intro x; rw [rightMulW_xi14 iso hu x.2]; exact B.add_mem
      (B.sub_mem (B.neg_mem (m x).1) (B.smul_mem _ (mJ x).2.1)) (B.smul_mem _ (mJ x).2.2.2)
  · intro x; rw [rightMulW_xi27 iso hu x.2]; exact B.sub_mem (B.add_mem
      (B.add_mem (B.neg_mem (m x).1) (B.smul_mem _ (mJ x).2.1)) (B.smul_mem _ (mJ x).2.2.1))
      (B.smul_mem _ (mJ x).2.2.2)
theorem rightMulW_mem_su3BlockEight {u : V} (hu : ‖u‖ = 1) {w : octW V}
    (hw : w ∈ su3BlockEight iso u) : rightMulW V (iso u).1 w ∈ su3BlockEight iso u := by
  rw [su3BlockEight_def] at hw ⊢; obtain ⟨A, hA, rfl⟩ := hw
  obtain ⟨s, hs, B, hB, rfl⟩ := Submodule.mem_sup.mp hA
  rw [tensorOfEndLM_apply, tensorOfEnd_add, map_add, rightMulW_tensorOfEnd, rightMulW_tensorOfEnd,
    hs.2.1, hB.2, tensorOfReal_zero, neg_zero, zero_add, zero_add, ← omegaEnd_def,
    ← tensorOfEnd_add, add_comm (omegaEnd iso u s)]
  exact ⟨B ∘ₗ crossEnd iso u + omegaEnd iso u s, Submodule.add_mem_sup
    (comp_crossEnd_mem_su3EightSymm iso hu hB) (omegaEnd_mem_su3EightSkew iso hu hs), by simp⟩
theorem rightMulW_mem_su3BlockTwelve (u : V) {w : octW V} (hw : w ∈ su3BlockTwelve iso u) :
    rightMulW V (iso u).1 w ∈ su3BlockTwelve iso u := by
  rw [su3BlockTwelve_def] at hw ⊢; obtain ⟨s, hs, rfl⟩ := hw
  rw [tensorOfEndLM_apply, rightMulW_tensorOfEnd, hs.2.1, tensorOfReal_zero, neg_zero, zero_add]
  exact ⟨s ∘ₗ crossEnd iso u, comp_crossEnd_mem_su3TwelveSymm iso u hs, by simp⟩
end BranchingAndBlocks
end Papers.arxiv_2606_08299
end
