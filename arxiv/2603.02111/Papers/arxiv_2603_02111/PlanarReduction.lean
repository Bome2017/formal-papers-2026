module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pham, Andrea Pinamonti, Dung The
   Tran, Boqing Xue, "Horizontal Kakeya maximal operators in finite Heisenberg groups: Exact
   exponents and applications", arXiv:2603.02111, https://arxiv.org/abs/2603.02111. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_02111.Defs
public import PaperLib.Combinatorics.FiniteFieldIncidence.KakeyaMaximal

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar Reduction, Planar $L^2$ Bound, and Diagonal Maximal Estimates

Formalization of Sections 2.2–2.4 and Section 3 of Pham, Pinamonti, Tran, and Xue
(`arXiv:2603.02111`) over finite symplectic Heisenberg groups `SymplecticHeisenberg F 1`,
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* Discrete $\ell^p$ embeddings (`lem_embed_mono`, `lem_embed_card`) and finite-set Riesz–Thorin
  interpolation (`interpolation_inequality`).
* Fiberwise $\ell^u$-aggregation `fiberAggNorm` (`\eqref{eq:Gu-norm}` in
  `finiteLpNorm_fiberAggNorm`), planar domination `lem_planar_domination`
  (`\eqref{eq:MH-by-Mpl}`), and the repaired non-reversibility example `quadSurface` under
  `¬ IsSquare (-η)` (`goodremark_planar_maximal`, `goodremark_horiz_maximal`).
* The planar line-family operator `planarLineOp` and its adjoint `planarLineOpAdjoint`, the
  operator identity $T T^* = (q - 1)I + J$ (`planarLineOp_mul_adjoint`), and the planar
  $\ell^2$ bound `lem_planar_l2`.
* Planar endpoint bounds (`lem_planar_endpoints`, `lem_planar_endpoint_one`,
  `lem_planar_endpoint_two`, `lem_planar_endpoint_top`), interpolated planar
  $\ell^u \to \ell^u$ bounds (`thm_planar_all_u` for all finite fields and
  `thm_planar_all_u_sqrt2` for `3 ≤ q ∨ 2 ≤ u`), diagonal rank-1 Heisenberg bounds (`thm_diag`,
  `thm_diag_sqrt2`), and the horizontal line-family operator `horizLineOp` with its `(1, ∞)` and
  `(2, 2)` bounds.

## Source correspondence

* `Submitted_version.tex` (`arXiv:2603.02111v2`): Sections 2.2–2.4 and Section 3 (Lemmas 2.1,
  2.2, 2.3, 2.5, 3.1, Remark 2.4, Theorems 3.2 and 3.3, and Eqs. (12)–(20)).
-/

public section

namespace Papers.arxiv_2603_02111

open scoped ENNReal Papers.arxiv_2603_02111

/-! ### 1. Planar Projection and Direction Equivalence -/

section PlanarEquiv

/-- Scoped `Fintype` instance on the projective line `Projectivization F (Fin 2 → F)`. -/
noncomputable scoped instance instFintypeProjFin2 {F : Type*} [Field F] [Fintype F] :
    Fintype (Projectivization F (Fin 2 → F)) := Fintype.ofFinite _

/-- Linear equivalence identifying `(Fin 1 → F) × (Fin 1 → F)` with `Fin 2 → F`. -/
def pairFin1EquivFin2 (F : Type*) [Field F] :
    ((Fin 1 → F) × (Fin 1 → F)) ≃ₗ[F] (Fin 2 → F) where
  toFun x := ![x.1 0, x.2 0]
  invFun v := (fun _ ↦ v 0, fun _ ↦ v 1)
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl
  left_inv x := by ext i <;> [exact Fin.eq_zero i ▸ rfl; exact Fin.eq_zero i ▸ rfl]
  right_inv v := by ext i; fin_cases i <;> rfl

@[simp]
theorem pairFin1EquivFin2_apply {F : Type*} [Field F] (x : (Fin 1 → F) × (Fin 1 → F)) :
    pairFin1EquivFin2 F x = ![x.1 0, x.2 0] := by
  rw [pairFin1EquivFin2]; rfl

@[simp]
theorem pairFin1EquivFin2_symm_apply {F : Type*} [Field F] (v : Fin 2 → F) :
    (pairFin1EquivFin2 F).symm v = (fun _ ↦ v 0, fun _ ↦ v 1) := by
  rw [pairFin1EquivFin2]; rfl

/-- Canonical equivalence between rank-1 horizontal directions `HorizDir F 1` and
`Projectivization F (Fin 2 → F)`. -/
def horizDirOneEquiv {F : Type*} [Field F] :
    HorizDir F 1 ≃ Projectivization F (Fin 2 → F) where
  toFun := Projectivization.map (pairFin1EquivFin2 F).toLinearMap (pairFin1EquivFin2 F).injective
  invFun := Projectivization.map (pairFin1EquivFin2 F).symm.toLinearMap
    (pairFin1EquivFin2 F).symm.injective
  left_inv d := by
    induction d using Projectivization.ind with | h v hv =>
    rw [Projectivization.map_mk, Projectivization.map_mk]
    congr 1; ext i <;> [exact Fin.eq_zero i ▸ rfl; exact Fin.eq_zero i ▸ rfl]
  right_inv ω := by
    induction ω using Projectivization.ind with | h v hv =>
    rw [Projectivization.map_mk, Projectivization.map_mk]
    congr 1; ext i; revert i; rw [Fin.forall_fin_two]; simp

@[simp]
theorem horizDirOneEquiv_mk {F : Type*} [Field F] (v : (Fin 1 → F) × (Fin 1 → F)) (hv : v ≠ 0) :
    horizDirOneEquiv (Projectivization.mk F v hv) =
      Projectivization.mk F ![v.1 0, v.2 0]
        (fun h ↦ hv (Prod.ext (funext fun i ↦ Fin.eq_zero i ▸ congrFun h 0)
          (funext fun i ↦ Fin.eq_zero i ▸ congrFun h 1))) := by
  simp only [horizDirOneEquiv, Equiv.coe_fn_mk, Projectivization.map_mk, LinearEquiv.coe_coe,
    pairFin1EquivFin2_apply]

@[simp]
theorem horizDirOneEquiv_symm_mk {F : Type*} [Field F] (v : Fin 2 → F) (hv : v ≠ 0) :
    horizDirOneEquiv.symm (Projectivization.mk F v hv) =
      Projectivization.mk F (fun _ ↦ v 0, fun _ ↦ v 1)
        (fun h ↦ hv (funext fun i ↦ by
          revert i; rw [Fin.forall_fin_two]
          exact ⟨congrFun (congrArg Prod.fst h) 0, congrFun (congrArg Prod.snd h) 0⟩)) := by
  simp only [horizDirOneEquiv, Equiv.coe_fn_symm_mk, Projectivization.map_mk, LinearEquiv.coe_coe,
    pairFin1EquivFin2_symm_apply]

@[simp]
theorem card_projFin2 {F : Type*} [Field F] [Fintype F] :
    Fintype.card (Projectivization F (Fin 2 → F)) = Fintype.card F + 1 := by
  rw [Fintype.card_congr horizDirOneEquiv.symm, card_horizDir_one]

private lemma finiteLpNorm_comp_equiv {α β E : Type*} [Fintype α] [Fintype β]
    [NormedAddCommGroup E] (e : α ≃ β) {p : ℝ≥0∞} (hp0 : p ≠ 0) (g : β → E) :
    MeasureTheory.finiteLpNorm p (g ∘ e) = MeasureTheory.finiteLpNorm p g := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · simp_rw [MeasureTheory.finiteLpNorm_top_eq_iSup]; exact e.iSup_comp (g := fun y ↦ ‖g y‖)
  · rw [MeasureTheory.finiteLpNorm_eq_sum_rpow hp0 hp_top,
      MeasureTheory.finiteLpNorm_eq_sum_rpow hp0 hp_top]
    congr 1; exact e.sum_comp (fun y ↦ ‖g y‖ ^ p.toReal)

private lemma sqrt2_rpow_card_nonneg {F : Type*} [Fintype F] (a : ℝ) :
    0 ≤ Real.sqrt 2 * (Fintype.card F : ℝ) ^ a :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end PlanarEquiv

/-! ### 2. Basic Lemmas in Analysis (Section 2.2) -/

section AnalysisLemmas

/-- Monotonicity embedding `‖g‖_s ≤ ‖g‖_r` for `1 ≤ r ≤ s` (`\label{lem:embed}`). -/
theorem lem_embed_mono {X : Type*} [Fintype X] {r s : ℝ≥0∞} (hr : 1 ≤ r) (hrs : r ≤ s)
    (g : X → ℂ) :
    MeasureTheory.finiteLpNorm s g ≤ MeasureTheory.finiteLpNorm r g :=
  MeasureTheory.finiteLpNorm_le_of_le hr hrs g

/-- Cardinality Hölder embedding `‖g‖_r ≤ |X|^{1/r - 1/s} ‖g‖_s` for `1 ≤ r ≤ s`
(`\label{lem:embed}`). -/
theorem lem_embed_card {X : Type*} [Fintype X] {r s : ℝ≥0∞} (hr : 1 ≤ r) (hrs : r ≤ s)
    (g : X → ℂ) :
    MeasureTheory.finiteLpNorm r g ≤
      (Fintype.card X : ℝ) ^ ((r⁻¹).toReal - (s⁻¹).toReal) *
        MeasureTheory.finiteLpNorm s g :=
  MeasureTheory.finiteLpNorm_le_card_rpow_mul hr hrs g

/-- Finite-set Riesz–Thorin interpolation (`\label{interpolation-inequality}`). -/
theorem interpolation_inequality {X Y : Type*} [Fintype X] [Fintype Y]
    (T : (X → ℂ) →ₗ[ℂ] (Y → ℂ)) {p₀ p₁ p r₀ r₁ r : ℝ≥0∞}
    (hr₀ : 1 ≤ r₀) (hr₁ : 1 ≤ r₁) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hr : r⁻¹ = ENNReal.ofReal (1 - θ) * r₀⁻¹ + ENNReal.ofReal θ * r₁⁻¹)
    {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (h₀ : ∀ g, MeasureTheory.finiteLpNorm r₀ (T g) ≤ C₀ * MeasureTheory.finiteLpNorm p₀ g)
    (h₁ : ∀ g, MeasureTheory.finiteLpNorm r₁ (T g) ≤ C₁ * MeasureTheory.finiteLpNorm p₁ g)
    (f : X → ℂ) :
    MeasureTheory.finiteLpNorm r (T f) ≤ C₀ ^ (1 - θ) * C₁ ^ θ * MeasureTheory.finiteLpNorm p f :=
  MeasureTheory.finiteLpNorm_rieszThorin hr₀ hr₁ hθ hp hr hC₀ hC₁ h₀ h₁ f

end AnalysisLemmas

/-! ### 3. Planar Domination Lemma and Non-Reversibility Example (Section 2.3) -/

section PlanarDomination

/-- Fiberwise $\ell^u$-norm $G(x, y) = \|F(x, y, \cdot)\|_{\ell^u(\mathbb{F}_q)}$ on
$\mathbb{F}_q^2$ (`\label{lem:planar-domination}`). -/
noncomputable def fiberAggNorm {F : Type*} [Fintype F] (u : ℝ≥0∞)
    (F_fun : SymplecticHeisenberg F 1 → ℂ) (z : Fin 2 → F) : ℝ :=
  MeasureTheory.finiteLpNorm u (fun t : F ↦ F_fun (SymplecticHeisenberg.mk1 (z 0) (z 1) t))

theorem fiberAggNorm_def {F : Type*} [Fintype F] (u : ℝ≥0∞)
    (F_fun : SymplecticHeisenberg F 1 → ℂ) (z : Fin 2 → F) :
    fiberAggNorm u F_fun z = MeasureTheory.finiteLpNorm u
      (fun t : F ↦ F_fun (SymplecticHeisenberg.mk1 (z 0) (z 1) t)) := by
  rw [fiberAggNorm]

@[simp]
theorem fiberAggNorm_nonneg {F : Type*} [Fintype F] (u : ℝ≥0∞)
    (F_fun : SymplecticHeisenberg F 1 → ℂ) (z : Fin 2 → F) :
    0 ≤ fiberAggNorm u F_fun z :=
  MeasureTheory.finiteLpNorm_nonneg u _

private def prodFin2EquivHeis (F : Type*) : (Fin 2 → F) × F ≃ SymplecticHeisenberg F 1 where
  toFun p := SymplecticHeisenberg.mk1 (p.1 0) (p.1 1) p.2
  invFun q := (![q.x 0, q.y 0], q.t)
  left_inv p := Prod.ext (funext fun i ↦ by fin_cases i <;> rfl) rfl
  right_inv q := by ext i <;> first | exact Fin.eq_zero i ▸ rfl | rfl

/-- Norm preservation `‖G‖_{\ell^u(\mathbb{F}_q^2)} = ‖F‖_{\ell^u(\mathbb{H}_1(\mathbb{F}_q))}`
(`\label{eq:Gu-norm}`). -/
theorem finiteLpNorm_fiberAggNorm {F : Type*} [Fintype F] {u : ℝ≥0∞} (hu : 1 ≤ u)
    (F_fun : SymplecticHeisenberg F 1 → ℂ) :
    MeasureTheory.finiteLpNorm u (fiberAggNorm u F_fun) = MeasureTheory.finiteLpNorm u F_fun := by
  have h1 : fiberAggNorm u F_fun =
      fun z : Fin 2 → F ↦ MeasureTheory.finiteLpNorm u (fun t : F ↦
        (F_fun ∘ prodFin2EquivHeis F) (z, t)) := by
    ext z; rw [fiberAggNorm_def]; rfl
  rw [h1, MeasureTheory.finiteLpNorm_prod hu (F_fun ∘ prodFin2EquivHeis F),
    finiteLpNorm_comp_equiv (prodFin2EquivHeis F) (zero_lt_one.trans_le hu).ne' F_fun]

private lemma image_proj_horizLineOfDir {F : Type*} [Field F] [Fintype F]
    [DecidableEq (Fin 2 → F)] (p : SymplecticHeisenberg F 1) (d : HorizDir F 1) :
    (horizLineOfDir p d).image (fun q : SymplecticHeisenberg F 1 ↦ ![q.x 0, q.y 0]) =
      FiniteFieldIncidence.vecAffineLineOfDir ![p.x 0, p.y 0] (horizDirOneEquiv d) := by
  have hd_eq : horizDirOneEquiv d =
      Projectivization.mk F ![d.rep.1 0, d.rep.2 0]
        (fun h ↦ d.rep_ne_zero (Prod.ext (funext fun i ↦ Fin.eq_zero i ▸ congrFun h 0)
          (funext fun i ↦ Fin.eq_zero i ▸ congrFun h 1))) := by
    conv_lhs => rw [← Projectivization.mk_rep d]
    rw [horizDirOneEquiv_mk]
  rw [hd_eq, FiniteFieldIncidence.vecAffineLineOfDir_mk]
  ext w
  simp only [Finset.mem_image, mem_horizLineOfDir_iff, FiniteFieldIncidence.mem_vecAffineLine_iff]
  constructor
  · rintro ⟨q, ⟨s, rfl⟩, rfl⟩; refine ⟨s, ?_⟩; ext i; fin_cases i <;> simp
  · rintro ⟨s, rfl⟩; refine ⟨p * ⟨s • d.rep.1, s • d.rep.2, 0⟩, ⟨s, rfl⟩, ?_⟩
    ext i; fin_cases i <;> simp

private lemma injOn_proj_horizLineOfDir {F : Type*} [Field F] [Fintype F]
    (p : SymplecticHeisenberg F 1) (d : HorizDir F 1) :
    Set.InjOn (fun q : SymplecticHeisenberg F 1 ↦ ![q.x 0, q.y 0]) (horizLineOfDir p d) := by
  intro q₁ hq₁ q₂ hq₂ hpi
  obtain ⟨s₁, rfl⟩ := mem_horizLineOfDir_iff.mp hq₁
  obtain ⟨s₂, rfl⟩ := mem_horizLineOfDir_iff.mp hq₂
  have hx : s₁ * d.rep.1 0 = s₂ * d.rep.1 0 := by simpa using congrFun hpi 0
  have hy : s₁ * d.rep.2 0 = s₂ * d.rep.2 0 := by simpa using congrFun hpi 1
  have hs : s₁ = s₂ := by
    by_cases ha : d.rep.1 0 ≠ 0
    · exact mul_right_cancel₀ ha hx
    · have hb : d.rep.2 0 ≠ 0 := fun hb0 ↦ d.rep_ne_zero (by
        ext i <;> [exact Fin.eq_zero i ▸ not_not.mp ha; exact Fin.eq_zero i ▸ hb0])
      exact mul_right_cancel₀ hb hy
  rw [hs]

/-- **Planar domination lemma** (`\label{lem:planar-domination}`, `\eqref{eq:MH-by-Mpl}`):
for `1 ≤ u`, `M_{H_1} F(d) ≤ M_2 G(d)` where `G = fiberAggNorm u F`. -/
theorem lem_planar_domination {F : Type*} [Field F] [Fintype F] {u : ℝ≥0∞} (hu : 1 ≤ u)
    (F_fun : SymplecticHeisenberg F 1 → ℂ) (d : HorizDir F 1) :
    horizKakeyaMaximal F_fun d ≤
      FiniteFieldIncidence.kakeyaMaximal (fiberAggNorm u F_fun) (horizDirOneEquiv d) := by
  classical
  let π : SymplecticHeisenberg F 1 → (Fin 2 → F) := fun q ↦ ![q.x 0, q.y 0]
  have hpt : ∀ q : SymplecticHeisenberg F 1, ‖F_fun q‖ ≤ fiberAggNorm u F_fun (π q) := by
    intro q
    have hq_eq : SymplecticHeisenberg.mk1 (π q 0) (π q 1) q.t = q := by
      ext i <;> first | exact Fin.eq_zero i ▸ rfl | rfl
    rw [fiberAggNorm_def]
    calc ‖F_fun q‖
        = ‖F_fun (SymplecticHeisenberg.mk1 (π q 0) (π q 1) q.t)‖ := by rw [hq_eq]
      _ ≤ MeasureTheory.finiteLpNorm ∞
            (fun t : F ↦ F_fun (SymplecticHeisenberg.mk1 (π q 0) (π q 1) t)) :=
          MeasureTheory.norm_apply_le_finiteLpNorm_top
            (fun t : F ↦ F_fun (SymplecticHeisenberg.mk1 (π q 0) (π q 1) t)) q.t
      _ ≤ MeasureTheory.finiteLpNorm u
            (fun t : F ↦ F_fun (SymplecticHeisenberg.mk1 (π q 0) (π q 1) t)) :=
          MeasureTheory.finiteLpNorm_le_of_le hu le_top _
  refine (horizKakeyaMaximal_le_iff F_fun d).mpr fun p ↦ ?_
  calc ∑ q ∈ horizLineOfDir p d, ‖F_fun q‖
      ≤ ∑ q ∈ horizLineOfDir p d, fiberAggNorm u F_fun (π q) :=
        Finset.sum_le_sum fun q _ ↦ hpt q
    _ = ∑ w ∈ (horizLineOfDir p d).image π, fiberAggNorm u F_fun w :=
        (Finset.sum_image (injOn_proj_horizLineOfDir p d)).symm
    _ = ∑ w ∈ FiniteFieldIncidence.vecAffineLineOfDir (π p) (horizDirOneEquiv d),
          |fiberAggNorm u F_fun w| := by
        rw [image_proj_horizLineOfDir p d]
        exact Finset.sum_congr rfl fun w _ ↦ (abs_of_nonneg (fiberAggNorm_nonneg u F_fun w)).symm
    _ ≤ FiniteFieldIncidence.kakeyaMaximal (fiberAggNorm u F_fun) (horizDirOneEquiv d) :=
        FiniteFieldIncidence.sum_vecAffineLineOfDir_le_kakeyaMaximal _ (π p) (horizDirOneEquiv d)

/-- The paraboloid $E_\phi = \{ (x, y, t) \in \mathbb{H}_1(F) \mid t = x^2 + \eta y^2 \}$
from `Remark \label{goodremark}`. -/
def quadSurface {F : Type*} [Field F] (η : F) : Set (SymplecticHeisenberg F 1) :=
  { p | p.t = p.x 0 ^ 2 + η * p.y 0 ^ 2 }

theorem quadSurface_def {F : Type*} [Field F] (η : F) :
    quadSurface η = { p | p.t = p.x 0 ^ 2 + η * p.y 0 ^ 2 } := by
  rw [quadSurface]

@[simp]
theorem mem_quadSurface_iff {F : Type*} [Field F] (η : F) (p : SymplecticHeisenberg F 1) :
    p ∈ quadSurface η ↔ p.t = p.x 0 ^ 2 + η * p.y 0 ^ 2 :=
  Iff.rfl

/-- Scoped decidability instance for `quadSurface η` when `F` has `DecidableEq`. -/
scoped instance instDecidablePredMemQuadSurface {F : Type*} [Field F] [DecidableEq F] (η : F) :
    DecidablePred (· ∈ quadSurface η) :=
  fun p ↦ decidable_of_iff (p.t = p.x 0 ^ 2 + η * p.y 0 ^ 2) (mem_quadSurface_iff η p).symm

/-- For any $\eta \in F$, the fiber-aggregated maximal function of $1_{E_\phi}$ is identically
$|F|$ (`Remark \label{goodremark}`). -/
theorem goodremark_planar_maximal {F : Type*} [Field F] [Fintype F] [DecidableEq F] (η : F)
    {u : ℝ≥0∞} (hu : 1 ≤ u) (ω : Projectivization F (Fin 2 → F)) :
    FiniteFieldIncidence.kakeyaMaximal
      (fiberAggNorm u (fun p ↦ if p ∈ quadSurface η then (1 : ℂ) else 0)) ω =
      (Fintype.card F : ℝ) := by
  classical
  let F_fun : SymplecticHeisenberg F 1 → ℂ := fun p ↦ if p ∈ quadSurface η then 1 else 0
  have hG : ∀ z : Fin 2 → F, fiberAggNorm u F_fun z = 1 := by
    intro z
    rw [fiberAggNorm_def]
    let t₀ : F := z 0 ^ 2 + η * z 1 ^ 2
    have hfun : (fun t : F ↦ F_fun (SymplecticHeisenberg.mk1 (z 0) (z 1) t)) =
        fun t : F ↦ if t ∈ ({t₀} : Finset F) then (1 : ℂ) else 0 := by
      ext t; by_cases ht : t = t₀ <;> simp [F_fun, t₀, ht]
    rw [hfun, MeasureTheory.finiteLpNorm_indicator_finset_complex hu {t₀}
      (Or.inl (Finset.singleton_nonempty t₀))]
    simp
  have hsum : ∀ p : Fin 2 → F,
      ∑ z ∈ FiniteFieldIncidence.vecAffineLineOfDir p ω, |fiberAggNorm u F_fun z| =
        (Fintype.card F : ℝ) := by
    intro p
    simp_rw [hG, abs_one, Finset.sum_const, FiniteFieldIncidence.card_vecAffineLineOfDir,
      nsmul_eq_mul, mul_one]
  refine le_antisymm ?_ ?_
  · rw [FiniteFieldIncidence.kakeyaMaximal_def]
    exact Finset.sup'_le _ _ fun p _ ↦ (hsum p).le
  · calc (Fintype.card F : ℝ)
        = ∑ z ∈ FiniteFieldIncidence.vecAffineLineOfDir 0 ω, |fiberAggNorm u F_fun z| :=
          (hsum 0).symm
      _ ≤ FiniteFieldIncidence.kakeyaMaximal (fiberAggNorm u F_fun) ω :=
          FiniteFieldIncidence.sum_vecAffineLineOfDir_le_kakeyaMaximal _ 0 ω

private lemma quad_form_ne_zero_of_not_isSquare_neg {F : Type*} [Field F] {η a b : F}
    (hneg : ¬ IsSquare (-η)) (hab : a ≠ 0 ∨ b ≠ 0) :
    a ^ 2 + η * b ^ 2 ≠ 0 := by
  intro h0
  rcases eq_or_ne b 0 with rfl | hb
  · exact hab.elim (fun h ↦ h (sq_eq_zero_iff.mp (by simpa using h0))) (fun h ↦ h rfl)
  · apply hneg
    refine ⟨a / b, ?_⟩
    rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 hb)]
    linear_combination -h0

private lemma card_finset_le_two_of_triple {α : Type*} (S : Finset α)
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x = y ∨ x = z ∨ y = z) :
    S.card ≤ 2 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · rcases (S.erase x).eq_empty_or_nonempty with h1 | ⟨y, hy⟩
    · have hsub : S ⊆ {x} := fun z hz ↦ by
        by_contra hzx
        have hmem : z ∈ S.erase x := Finset.mem_erase.mpr ⟨by simpa using hzx, hz⟩
        rw [h1] at hmem; exact Finset.notMem_empty z hmem
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
      have hsub : S ⊆ {x, y} := fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases h x hx y (Finset.mem_erase.mp hy).2 z hz with hxy | hxz | hyz
        · exact absurd hxy hyx.symm
        · exact Or.inl hxz.symm
        · exact Or.inr hyz.symm
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le x {y}).trans (by simp))

/-- Repaired `Remark \label{goodremark}`: when `-η` is a non-square in `F`, every horizontal
line meets `quadSurface η` in at most `2` points, so `horizKakeyaMaximal 1_{E_ϕ} d ≤ 2`. -/
theorem goodremark_horiz_maximal {F : Type*} [Field F] [Fintype F] [DecidableEq F] (η : F)
    (hneg : ¬ IsSquare (-η)) (d : HorizDir F 1) :
    horizKakeyaMaximal (fun p ↦ if p ∈ quadSurface η then (1 : ℂ) else 0) d ≤ 2 := by
  classical
  let F_fun : SymplecticHeisenberg F 1 → ℂ := fun p ↦ if p ∈ quadSurface η then 1 else 0
  refine (horizKakeyaMaximal_le_iff F_fun d).mpr fun p ↦ ?_
  let v := d.rep
  have hab : v.1 0 ≠ 0 ∨ v.2 0 ≠ 0 := by
    by_contra h0; push Not at h0
    exact d.rep_ne_zero (by ext i <;> [exact Fin.eq_zero i ▸ h0.1; exact Fin.eq_zero i ▸ h0.2])
  have hc2 : v.1 0 ^ 2 + η * v.2 0 ^ 2 ≠ 0 :=
    quad_form_ne_zero_of_not_isSquare_neg hneg hab
  let c₂ : F := v.1 0 ^ 2 + η * v.2 0 ^ 2
  let c₁ : F := 2 * (p.x 0 * v.1 0 + η * p.y 0 * v.2 0) - (p.x 0 * v.2 0 - p.y 0 * v.1 0)
  let c₀ : F := p.x 0 ^ 2 + η * p.y 0 ^ 2 - p.t
  let q_poly : F → F := fun s ↦ c₂ * s ^ 2 + c₁ * s + c₀
  have hmem_quad : ∀ s : F, p * ⟨s • v.1, s • v.2, 0⟩ ∈ quadSurface η ↔ q_poly s = 0 := by
    intro s
    rw [mem_quadSurface_iff]
    simp only [SymplecticHeisenberg.mul_t, SymplecticHeisenberg.mul_x, SymplecticHeisenberg.mul_y,
      add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Finset.univ_unique,
      Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
    dsimp only [q_poly, c₂, c₁, c₀]
    exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
  let S : Finset F := Finset.univ.filter (fun s : F ↦ q_poly s = 0)
  have hS_card : S.card ≤ 2 := by
    refine card_finset_le_two_of_triple S fun s₁ hs₁ s₂ hs₂ s₃ hs₃ ↦ ?_
    have hid : c₂ * (s₁ - s₂) * (s₁ - s₃) * (s₂ - s₃) =
        (q_poly s₁ - q_poly s₂) * (s₁ - s₃) - (q_poly s₁ - q_poly s₃) * (s₁ - s₂) := by
      dsimp only [q_poly]; ring
    rw [(Finset.mem_filter.mp hs₁).2, (Finset.mem_filter.mp hs₂).2,
      (Finset.mem_filter.mp hs₃).2] at hid
    simp only [sub_self, zero_mul, mul_eq_zero] at hid
    rcases hid with ((hc | h12) | h13) | h23
    · exact absurd hc hc2
    · exact Or.inl (sub_eq_zero.mp h12)
    · exact Or.inr (Or.inl (sub_eq_zero.mp h13))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h23))
  have hinj : Function.Injective (fun s : F ↦ p * ⟨s • v.1, s • v.2, 0⟩) := by
    intro s₁ s₂ hs
    have hm := mul_left_cancel hs
    rcases hab with ha | hb
    · exact mul_right_cancel₀ ha (by simpa using congrFun (congrArg SymplecticHeisenberg.x hm) 0)
    · exact mul_right_cancel₀ hb (by simpa using congrFun (congrArg SymplecticHeisenberg.y hm) 0)
  have himg : (horizLineOfDir p d).filter (· ∈ quadSurface η) =
      S.image (fun s : F ↦ p * ⟨s • v.1, s • v.2, 0⟩) := by
    ext z
    simp only [Finset.mem_filter, mem_horizLineOfDir_iff, Finset.mem_image, S, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨s, rfl⟩, hz⟩; exact ⟨s, (hmem_quad s).mp hz, rfl⟩
    · rintro ⟨s, hs, rfl⟩; exact ⟨⟨s, rfl⟩, (hmem_quad s).mpr hs⟩
  have hsum_eq : ∑ z ∈ horizLineOfDir p d, ‖F_fun z‖ = (S.card : ℝ) := by
    have hterm : ∀ z : SymplecticHeisenberg F 1,
        ‖F_fun z‖ = if z ∈ quadSurface η then (1 : ℝ) else 0 := fun z ↦ by
      dsimp only [F_fun]; split_ifs <;> simp
    simp_rw [hterm, Finset.sum_boole, himg, Finset.card_image_of_injective _ hinj]
  rw [hsum_eq]
  exact_mod_cast hS_card

end PlanarDomination

/-! ### 4. Planar Kakeya $\ell^2$ Bound via $T T^* = (q - 1)I + J$ (Section 2.4) -/

section PlanarL2

/-- The linear operator `(T h)(ω) = ∑ x ∈ vecAffineLineOfDir (p ω) ω, h x` associated to a
choice of one planar affine line per projective direction `ω ∈ ℙ¹(F)`. -/
noncomputable def planarLineOp {F : Type*} [Field F] [Fintype F]
    (p : Projectivization F (Fin 2 → F) → (Fin 2 → F)) :
    ((Fin 2 → F) → ℂ) →ₗ[ℂ] (Projectivization F (Fin 2 → F) → ℂ) where
  toFun h ω := ∑ x ∈ FiniteFieldIncidence.vecAffineLineOfDir (p ω) ω, h x
  map_add' h₁ h₂ := by ext ω; simp [Finset.sum_add_distrib]
  map_smul' c h := by ext ω; simp [Finset.mul_sum]

@[simp]
theorem planarLineOp_apply {F : Type*} [Field F] [Fintype F]
    (p : Projectivization F (Fin 2 → F) → (Fin 2 → F))
    (h : (Fin 2 → F) → ℂ) (ω : Projectivization F (Fin 2 → F)) :
    planarLineOp p h ω = ∑ x ∈ FiniteFieldIncidence.vecAffineLineOfDir (p ω) ω, h x := by
  rw [planarLineOp]; rfl

/-- The $\ell^2$-adjoint `(T^* g)(x) = ∑_{ω : ℙ¹(F)} g(ω) 1_{ℓ_ω}(x)` of `planarLineOp p`. -/
noncomputable def planarLineOpAdjoint {F : Type*} [Field F] [Fintype F]
    (p : Projectivization F (Fin 2 → F) → (Fin 2 → F)) :
    (Projectivization F (Fin 2 → F) → ℂ) →ₗ[ℂ] ((Fin 2 → F) → ℂ) where
  toFun g x := by
    classical
    exact ∑ ω : Projectivization F (Fin 2 → F),
      if x ∈ FiniteFieldIncidence.vecAffineLineOfDir (p ω) ω then g ω else 0
  map_add' g₁ g₂ := by
    classical
    ext x; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_; split_ifs <;> simp
  map_smul' c g := by
    classical
    ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_; split_ifs <;> simp

theorem planarLineOpAdjoint_apply {F : Type*} [Field F] [Fintype F]
    [DecidableEq (Fin 2 → F)] (p : Projectivization F (Fin 2 → F) → (Fin 2 → F))
    (g : Projectivization F (Fin 2 → F) → ℂ) (x : Fin 2 → F) :
    planarLineOpAdjoint p g x = ∑ ω : Projectivization F (Fin 2 → F),
      if x ∈ FiniteFieldIncidence.vecAffineLineOfDir (p ω) ω then g ω else 0 := by
  classical
  rw [planarLineOpAdjoint]; simp only [LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_; split_ifs <;> rfl

/-- The rank-one all-ones operator `(J g)(ω) = ∑ ω', g ω'` on `ι → ℂ`. -/
def allOnesOp {ι : Type*} [Fintype ι] : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) where
  toFun g _ := ∑ ω' : ι, g ω'
  map_add' g₁ g₂ := by ext _; simp [Finset.sum_add_distrib]
  map_smul' c g := by ext _; simp [Finset.mul_sum]

@[simp]
theorem allOnesOp_apply {ι : Type*} [Fintype ι] (g : ι → ℂ) (ω : ι) :
    allOnesOp g ω = ∑ ω' : ι, g ω' := by
  rw [allOnesOp]; rfl

/-- Adjoint identity `⟨T h, g⟩ = ⟨h, T^* g⟩` for `planarLineOp` and `planarLineOpAdjoint`. -/
theorem planarLineOp_adjoint_inner {F : Type*} [Field F] [Fintype F]
    (p : Projectivization F (Fin 2 → F) → (Fin 2 → F))
    (h : (Fin 2 → F) → ℂ) (g : Projectivization F (Fin 2 → F) → ℂ) :
    ∑ ω : Projectivization F (Fin 2 → F), planarLineOp p h ω * starRingEnd ℂ (g ω) =
      ∑ x : Fin 2 → F, h x * starRingEnd ℂ (planarLineOpAdjoint p g x) := by
  classical
  simp_rw [planarLineOp_apply, planarLineOpAdjoint_apply, Finset.sum_mul, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hrhs : (∑ x : Fin 2 → F,
      h x * starRingEnd ℂ (if x ∈ FiniteFieldIncidence.vecAffineLineOfDir (p ω) ω
        then g ω else 0)) =
      ∑ x : Fin 2 → F, if x ∈ FiniteFieldIncidence.vecAffineLineOfDir (p ω) ω
        then h x * starRingEnd ℂ (g ω) else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp
  rw [hrhs, Finset.sum_ite_mem, Finset.univ_inter]

private lemma det_rep_ne_zero_of_ne {F : Type*} [Field F]
    {ω₁ ω₂ : Projectivization F (Fin 2 → F)} (hω : ω₁ ≠ ω₂) :
    ω₁.rep 0 * ω₂.rep 1 - ω₁.rep 1 * ω₂.rep 0 ≠ 0 := by
  intro hdet
  have hmul : ω₁.rep 0 * ω₂.rep 1 = ω₁.rep 1 * ω₂.rep 0 := sub_eq_zero.mp hdet
  apply hω
  rw [← Projectivization.mk_rep ω₁, ← Projectivization.mk_rep ω₂, eq_comm,
    Projectivization.mk_eq_mk_iff']
  by_cases h0 : ω₁.rep 0 ≠ 0
  · refine ⟨ω₂.rep 0 / ω₁.rep 0, ?_⟩
    ext i; revert i; rw [Fin.forall_fin_two]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨div_mul_cancel₀ _ h0,
      by rw [div_mul_eq_mul_div, mul_comm (ω₂.rep 0), ← hmul, mul_div_cancel_left₀ _ h0]⟩
  · have h0' : ω₁.rep 0 = 0 := not_not.mp h0
    have h1 : ω₁.rep 1 ≠ 0 := fun h1' ↦ ω₁.rep_ne_zero (by
      ext i; revert i; rw [Fin.forall_fin_two]; exact ⟨h0', h1'⟩)
    have hw0 : ω₂.rep 0 = 0 :=
      (mul_eq_zero.mp (by simpa [h0'] using hmul.symm)).resolve_left h1
    refine ⟨ω₂.rep 1 / ω₁.rep 1, ?_⟩
    ext i; revert i; rw [Fin.forall_fin_two]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨by simp [h0', hw0], div_mul_cancel₀ _ h1⟩

/-- Two planar affine lines with distinct projective directions meet in a unique point. -/
theorem card_inter_vecAffineLineOfDir_fin2_eq_one {F : Type*} [Field F] [Fintype F]
    [DecidableEq (Fin 2 → F)] {p₁ p₂ : Fin 2 → F}
    {ω₁ ω₂ : Projectivization F (Fin 2 → F)} (hω : ω₁ ≠ ω₂) :
    (FiniteFieldIncidence.vecAffineLineOfDir p₁ ω₁ ∩
      FiniteFieldIncidence.vecAffineLineOfDir p₂ ω₂).card = 1 := by
  refine le_antisymm (FiniteFieldIncidence.card_inter_vecAffineLineOfDir_le_one hω) ?_
  rw [Finset.one_le_card]
  let det : F := ω₁.rep 0 * ω₂.rep 1 - ω₁.rep 1 * ω₂.rep 0
  have hdet : det ≠ 0 := det_rep_ne_zero_of_ne hω
  let s₁ : F := ((p₂ 0 - p₁ 0) * ω₂.rep 1 - (p₂ 1 - p₁ 1) * ω₂.rep 0) / det
  let s₂ : F := ((p₂ 0 - p₁ 0) * ω₁.rep 1 - (p₂ 1 - p₁ 1) * ω₁.rep 0) / det
  have hpt : p₁ + s₁ • ω₁.rep = p₂ + s₂ • ω₂.rep := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : p₁ i + s₁ * ω₁.rep i =
        (p₁ i * det + ((p₂ 0 - p₁ 0) * ω₂.rep 1 - (p₂ 1 - p₁ 1) * ω₂.rep 0) * ω₁.rep i) /
          det := by
      dsimp only [s₁]; rw [div_mul_eq_mul_div, add_div, mul_div_cancel_right₀ _ hdet]
    have h2 : p₂ i + s₂ * ω₂.rep i =
        (p₂ i * det + ((p₂ 0 - p₁ 0) * ω₁.rep 1 - (p₂ 1 - p₁ 1) * ω₁.rep 0) * ω₂.rep i) /
          det := by
      dsimp only [s₂]; rw [div_mul_eq_mul_div, add_div, mul_div_cancel_right₀ _ hdet]
    rw [h1, h2]; congr 1; dsimp only [det]
    clear h1 h2; revert i; rw [Fin.forall_fin_two]
    exact ⟨by ring, by ring⟩
  refine ⟨p₁ + s₁ • ω₁.rep, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
  · rw [FiniteFieldIncidence.vecAffineLineOfDir_def, FiniteFieldIncidence.mem_vecAffineLine_iff]
    exact ⟨s₁, rfl⟩
  · rw [FiniteFieldIncidence.vecAffineLineOfDir_def, FiniteFieldIncidence.mem_vecAffineLine_iff]
    exact ⟨s₂, hpt.symm⟩

/-- Operator identity $T T^* = (q - 1)I + J$ (`\label{eq:TTstar}`). -/
theorem planarLineOp_mul_adjoint {F : Type*} [Field F] [Fintype F]
    (p : Projectivization F (Fin 2 → F) → (Fin 2 → F)) :
    planarLineOp p ∘ₗ planarLineOpAdjoint p =
      ((Fintype.card F : ℂ) - 1) • LinearMap.id + allOnesOp := by
  classical
  refine LinearMap.ext fun g ↦ funext fun ω ↦ ?_
  simp only [LinearMap.comp_apply, planarLineOp_apply, planarLineOpAdjoint_apply,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, allOnesOp_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ ω' : Projectivization F (Fin 2 → F),
      (∑ x ∈ FiniteFieldIncidence.vecAffineLineOfDir (p ω) ω,
        if x ∈ FiniteFieldIncidence.vecAffineLineOfDir (p ω') ω' then g ω' else 0) =
        if ω' = ω then (Fintype.card F : ℂ) * g ω else g ω' := by
    intro ω'
    rw [Finset.sum_ite_mem]
    simp only [Finset.sum_const, nsmul_eq_mul]
    by_cases hω : ω' = ω
    · subst hω; simp [FiniteFieldIncidence.card_vecAffineLineOfDir]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hω,
        card_inter_vecAffineLineOfDir_fin2_eq_one (Ne.symm hω), Nat.cast_one, one_mul]
  have hsplit : ∀ ω' : Projectivization F (Fin 2 → F),
      (if ω' = ω then (Fintype.card F : ℂ) * g ω else g ω') =
        (if ω' = ω then ((Fintype.card F : ℂ) - 1) * g ω else 0) + g ω' := fun ω' ↦ by
    split_ifs with h <;> [subst h; skip] <;> ring
  simp_rw [hterm, hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Exact $\ell^2$ identity `‖T^* g‖_2^2 = (q - 1)‖g‖_2^2 + |∑_ω g(ω)|^2`. -/
theorem planarLineOpAdjoint_l2_norm_sq {F : Type*} [Field F] [Fintype F]
    (p : Projectivization F (Fin 2 → F) → (Fin 2 → F))
    (g : Projectivization F (Fin 2 → F) → ℂ) :
    MeasureTheory.finiteLpNorm 2 (planarLineOpAdjoint p g) ^ 2 =
      ((Fintype.card F : ℝ) - 1) * MeasureTheory.finiteLpNorm 2 g ^ 2 +
        ‖∑ ω : Projectivization F (Fin 2 → F), g ω‖ ^ 2 := by
  have hmul_re : ∀ z : ℂ, (z * starRingEnd ℂ z).re = ‖z‖ ^ 2 := fun z ↦ by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hadj := congrArg Complex.re (planarLineOp_adjoint_inner p (planarLineOpAdjoint p g) g)
  rw [Complex.re_sum, Complex.re_sum] at hadj
  have hrhs : ∑ x : Fin 2 → F, (planarLineOpAdjoint p g x *
      starRingEnd ℂ (planarLineOpAdjoint p g x)).re =
      MeasureTheory.finiteLpNorm 2 (planarLineOpAdjoint p g) ^ 2 := by
    rw [MeasureTheory.finiteLpNorm_two_sq]; exact Finset.sum_congr rfl fun x _ ↦ hmul_re _
  have hop : ∀ ω : Projectivization F (Fin 2 → F),
      planarLineOp p (planarLineOpAdjoint p g) ω =
        ((Fintype.card F : ℂ) - 1) * g ω + ∑ ω', g ω' := fun ω ↦
    congrFun (congrFun (congrArg DFunLike.coe (planarLineOp_mul_adjoint p)) g) ω
  have hlhs : ∑ ω : Projectivization F (Fin 2 → F),
      (planarLineOp p (planarLineOpAdjoint p g) ω * starRingEnd ℂ (g ω)).re =
      ((Fintype.card F : ℝ) - 1) * MeasureTheory.finiteLpNorm 2 g ^ 2 +
        ‖∑ ω : Projectivization F (Fin 2 → F), g ω‖ ^ 2 := by
    have hsum_c : ∑ ω : Projectivization F (Fin 2 → F),
        planarLineOp p (planarLineOpAdjoint p g) ω * starRingEnd ℂ (g ω) =
        (((Fintype.card F : ℝ) - 1 : ℝ) : ℂ) *
          (∑ ω : Projectivization F (Fin 2 → F), g ω * starRingEnd ℂ (g ω)) +
          (∑ ω' : Projectivization F (Fin 2 → F), g ω') *
            starRingEnd ℂ (∑ ω : Projectivization F (Fin 2 → F), g ω) := by
      simp_rw [hop, add_mul, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) ?_ (by rw [← Finset.mul_sum, map_sum])
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ ↦ by push_cast; ring
    rw [← Complex.re_sum, hsum_c, Complex.add_re, Complex.re_ofReal_mul, Complex.re_sum,
      hmul_re, MeasureTheory.finiteLpNorm_two_sq]
    congr 2; exact Finset.sum_congr rfl fun ω _ ↦ hmul_re (g ω)
  linarith

private lemma sq_sqrt2_rpow_half_mul {q : ℝ} (hq : 0 ≤ q) (X : ℝ) :
    (Real.sqrt 2 * q ^ (1 / 2 : ℝ) * X) ^ 2 = 2 * q * X ^ 2 := by
  rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, ← Real.rpow_natCast (q ^ (1 / 2 : ℝ)) 2,
    ← Real.rpow_mul hq]
  norm_num

/-- Adjoint $\ell^2$ bound `‖T^* g‖_2 ≤ √2 q^{1/2} ‖g‖_2`. -/
theorem planarLineOpAdjoint_l2_bound {F : Type*} [Field F] [Fintype F]
    (p : Projectivization F (Fin 2 → F) → (Fin 2 → F))
    (g : Projectivization F (Fin 2 → F) → ℂ) :
    MeasureTheory.finiteLpNorm 2 (planarLineOpAdjoint p g) ≤
      Real.sqrt 2 * (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * MeasureTheory.finiteLpNorm 2 g := by
  let q : ℝ := Fintype.card F
  have hcs : ‖∑ ω : Projectivization F (Fin 2 → F), g ω‖ ^ 2 ≤
      (q + 1) * MeasureTheory.finiteLpNorm 2 g ^ 2 := by
    have h1 : ‖∑ ω : Projectivization F (Fin 2 → F), g ω‖ ^ 2 ≤
        (∑ ω : Projectivization F (Fin 2 → F), ‖g ω‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Projectivization F (Fin 2 → F) ↦ (1 : ℝ)) (fun ω ↦ ‖g ω‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      card_projFin2, Nat.cast_add, Nat.cast_one, ← MeasureTheory.finiteLpNorm_two_sq] at h2
    exact h1.trans h2
  have hsq : MeasureTheory.finiteLpNorm 2 (planarLineOpAdjoint p g) ^ 2 ≤
      (Real.sqrt 2 * q ^ (1 / 2 : ℝ) * MeasureTheory.finiteLpNorm 2 g) ^ 2 := by
    have hnorm := planarLineOpAdjoint_l2_norm_sq p g
    rw [sq_sqrt2_rpow_half_mul (Nat.cast_nonneg _)]
    dsimp only [q] at hcs ⊢; linarith
  exact le_of_sq_le_sq hsq
    (mul_nonneg (sqrt2_rpow_card_nonneg (1 / 2 : ℝ)) (MeasureTheory.finiteLpNorm_nonneg 2 g))

/-- Uniform $\ell^2$ bound `‖T h‖_2 ≤ √2 q^{1/2} ‖h‖_2` for any planar line-family operator
(`eq111` in `Lemma \label{lem:planar-l2}`). -/
theorem planarLineOp_l2_bound {F : Type*} [Field F] [Fintype F]
    (p : Projectivization F (Fin 2 → F) → (Fin 2 → F)) (h : (Fin 2 → F) → ℂ) :
    MeasureTheory.finiteLpNorm 2 (planarLineOp p h) ≤
      Real.sqrt 2 * (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * MeasureTheory.finiteLpNorm 2 h := by
  let q : ℝ := Fintype.card F
  have hq : 0 ≤ q := Nat.cast_nonneg _
  let T := planarLineOp p
  let Tstar := planarLineOpAdjoint p
  have hTh_nonneg : 0 ≤ MeasureTheory.finiteLpNorm 2 (T h) :=
    MeasureTheory.finiteLpNorm_nonneg 2 _
  rcases hTh_nonneg.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (sqrt2_rpow_card_nonneg (1 / 2 : ℝ)) (MeasureTheory.finiteLpNorm_nonneg 2 h)
  · have hinner : MeasureTheory.finiteLpNorm 2 (T h) ^ 2 ≤
        ∑ x : Fin 2 → F, ‖h x‖ * ‖Tstar (T h) x‖ := by
      have hre : MeasureTheory.finiteLpNorm 2 (T h) ^ 2 =
          (∑ ω : Projectivization F (Fin 2 → F), T h ω * starRingEnd ℂ (T h ω)).re := by
        rw [MeasureTheory.finiteLpNorm_two_sq, Complex.re_sum]
        exact Finset.sum_congr rfl fun ω _ ↦ by
          rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [hre, planarLineOp_adjoint_inner p h (T h)]
      refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
      exact Finset.sum_le_sum fun x _ ↦ by rw [norm_mul, Complex.norm_conj]
    have hcs_sq : (MeasureTheory.finiteLpNorm 2 (T h) ^ 2) ^ 2 ≤
        MeasureTheory.finiteLpNorm 2 h ^ 2 * MeasureTheory.finiteLpNorm 2 (Tstar (T h)) ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun x : Fin 2 → F ↦ ‖h x‖) (fun x : Fin 2 → F ↦ ‖Tstar (T h) x‖)
      rw [← MeasureTheory.finiteLpNorm_two_sq, ← MeasureTheory.finiteLpNorm_two_sq] at hcs
      exact (pow_le_pow_left₀ (sq_nonneg _) hinner 2).trans hcs
    have hadj_sq : MeasureTheory.finiteLpNorm 2 (Tstar (T h)) ^ 2 ≤
        2 * q * MeasureTheory.finiteLpNorm 2 (T h) ^ 2 :=
      (pow_le_pow_left₀ (MeasureTheory.finiteLpNorm_nonneg 2 _)
        (planarLineOpAdjoint_l2_bound p (T h)) 2).trans_eq (sq_sqrt2_rpow_half_mul hq _)
    have h4 : MeasureTheory.finiteLpNorm 2 (T h) ^ 2 * MeasureTheory.finiteLpNorm 2 (T h) ^ 2 ≤
        (2 * q * MeasureTheory.finiteLpNorm 2 h ^ 2) *
          MeasureTheory.finiteLpNorm 2 (T h) ^ 2 := by
      rw [← sq]
      exact hcs_sq.trans ((mul_le_mul_of_nonneg_left hadj_sq (sq_nonneg _)).trans_eq (by ring))
    have h2 : MeasureTheory.finiteLpNorm 2 (T h) ^ 2 ≤
        (Real.sqrt 2 * q ^ (1 / 2 : ℝ) * MeasureTheory.finiteLpNorm 2 h) ^ 2 := by
      rw [sq_sqrt2_rpow_half_mul hq]
      exact le_of_mul_le_mul_right h4 (sq_pos_of_pos hpos)
    exact le_of_sq_le_sq h2
      (mul_nonneg (sqrt2_rpow_card_nonneg (1 / 2 : ℝ)) (MeasureTheory.finiteLpNorm_nonneg 2 h))

/-- **Planar Kakeya $\ell^2$ bound** (`\label{lem:planar-l2}`):
`‖M_2 f‖_{\ell^2(\mathbb{P}^1(\mathbb{F}_q))} ≤ √2 q^{1/2} ‖f‖_{\ell^2(\mathbb{F}_q^2)}`. -/
theorem lem_planar_l2 {F : Type*} [Field F] [Fintype F] (f : (Fin 2 → F) → ℂ) :
    MeasureTheory.finiteLpNorm 2 (FiniteFieldIncidence.kakeyaMaximal (fun z ↦ ‖f z‖)) ≤
      Real.sqrt 2 * (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * MeasureTheory.finiteLpNorm 2 f := by
  simpa only [MeasureTheory.finiteLpNorm_norm] using
    FiniteFieldIncidence.planar_kakeyaMaximal_l2_bound (fun z ↦ ‖f z‖)

end PlanarL2

/-! ### 5. Planar Endpoints, All-$u$ Bounds, Diagonal Bounds, and Line Operators (Section 3) -/

section PlanarAllU

private lemma planarLineOp_one_one {F : Type*} [Field F] [Fintype F]
    (p : Projectivization F (Fin 2 → F) → (Fin 2 → F)) (f : (Fin 2 → F) → ℂ) :
    MeasureTheory.finiteLpNorm 1 (planarLineOp p f) ≤
      ((Fintype.card F : ℝ) + 1) * MeasureTheory.finiteLpNorm 1 f := by
  rw [MeasureTheory.finiteLpNorm_one, MeasureTheory.finiteLpNorm_one]
  calc ∑ ω : Projectivization F (Fin 2 → F), ‖planarLineOp p f ω‖
      ≤ ∑ ω : Projectivization F (Fin 2 → F),
          ∑ z ∈ FiniteFieldIncidence.vecAffineLineOfDir (p ω) ω, ‖f z‖ :=
        Finset.sum_le_sum fun ω _ ↦ norm_sum_le _ _
    _ ≤ ∑ _ω : Projectivization F (Fin 2 → F), ∑ z : Fin 2 → F, ‖f z‖ :=
        Finset.sum_le_sum fun ω _ ↦
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ norm_nonneg _
    _ = ((Fintype.card F : ℝ) + 1) * ∑ z : Fin 2 → F, ‖f z‖ := by
        rw [Finset.sum_const, Finset.card_univ, card_projFin2, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one]

private lemma planarLineOp_top_top {F : Type*} [Field F] [Fintype F]
    (p : Projectivization F (Fin 2 → F) → (Fin 2 → F)) (f : (Fin 2 → F) → ℂ) :
    MeasureTheory.finiteLpNorm ∞ (planarLineOp p f) ≤
      (Fintype.card F : ℝ) * MeasureTheory.finiteLpNorm ∞ f := by
  refine (MeasureTheory.finiteLpNorm_top_le_iff
    (mul_nonneg (Nat.cast_nonneg _) (MeasureTheory.finiteLpNorm_nonneg ∞ f)) _).mpr fun ω ↦ ?_
  calc ‖planarLineOp p f ω‖
      ≤ ∑ z ∈ FiniteFieldIncidence.vecAffineLineOfDir (p ω) ω, ‖f z‖ := norm_sum_le _ _
    _ ≤ ∑ _z ∈ FiniteFieldIncidence.vecAffineLineOfDir (p ω) ω,
          MeasureTheory.finiteLpNorm ∞ f :=
        Finset.sum_le_sum fun z _ ↦ MeasureTheory.norm_apply_le_finiteLpNorm_top f z
    _ = (Fintype.card F : ℝ) * MeasureTheory.finiteLpNorm ∞ f := by
        rw [Finset.sum_const, FiniteFieldIncidence.card_vecAffineLineOfDir, nsmul_eq_mul]

private lemma exists_planarLineOp_eq_kakeyaMaximal {F : Type*} [Field F] [Fintype F]
    (u : ℝ≥0∞) (G : (Fin 2 → F) → ℝ) (hG : ∀ z, 0 ≤ G z) :
    ∃ p : Projectivization F (Fin 2 → F) → (Fin 2 → F),
      MeasureTheory.finiteLpNorm u (FiniteFieldIncidence.kakeyaMaximal G) =
        MeasureTheory.finiteLpNorm u (planarLineOp p (fun z ↦ (G z : ℂ))) ∧
      MeasureTheory.finiteLpNorm u (fun z ↦ (G z : ℂ)) = MeasureTheory.finiteLpNorm u G := by
  classical
  let p : Projectivization F (Fin 2 → F) → (Fin 2 → F) := fun ω ↦
    Classical.choose (FiniteFieldIncidence.exists_vecAffineLineOfDir_eq_kakeyaMaximal G ω)
  have hp : ∀ ω, FiniteFieldIncidence.kakeyaMaximal G ω =
      ∑ z ∈ FiniteFieldIncidence.vecAffineLineOfDir (p ω) ω, |G z| := fun ω ↦
    Classical.choose_spec (FiniteFieldIncidence.exists_vecAffineLineOfDir_eq_kakeyaMaximal G ω)
  refine ⟨p, ?_, ?_⟩
  · rw [← MeasureTheory.finiteLpNorm_norm u (planarLineOp p (fun z ↦ (G z : ℂ)))]
    congr 1; ext ω
    rw [planarLineOp_apply, ← Complex.ofReal_sum, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun z _ ↦ hG z), hp ω]
    exact Finset.sum_congr rfl fun z _ ↦ abs_of_nonneg (hG z)
  · rw [← MeasureTheory.finiteLpNorm_norm u (fun z ↦ (G z : ℂ))]
    congr 1; ext z; rw [Complex.norm_real, Real.norm_of_nonneg (hG z)]

/-- Planar `(1, 1)` endpoint bound (`\eqref{eq:pl-11}`). -/
theorem lem_planar_endpoint_one {F : Type*} [Field F] [Fintype F]
    (G : (Fin 2 → F) → ℝ) (hG : ∀ z, 0 ≤ G z) :
    MeasureTheory.finiteLpNorm 1 (FiniteFieldIncidence.kakeyaMaximal G) ≤
      ((Fintype.card F : ℝ) + 1) * MeasureTheory.finiteLpNorm 1 G := by
  obtain ⟨p, hM, hnorm⟩ := exists_planarLineOp_eq_kakeyaMaximal 1 G hG
  rw [hM, ← hnorm]
  exact planarLineOp_one_one p _

/-- Planar `(2, 2)` endpoint bound (`\eqref{eq:pl-22}`). -/
theorem lem_planar_endpoint_two {F : Type*} [Field F] [Fintype F] (G : (Fin 2 → F) → ℝ) :
    MeasureTheory.finiteLpNorm 2 (FiniteFieldIncidence.kakeyaMaximal G) ≤
      Real.sqrt 2 * (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * MeasureTheory.finiteLpNorm 2 G :=
  FiniteFieldIncidence.planar_kakeyaMaximal_l2_bound G

/-- Planar `(∞, ∞)` endpoint bound (`\eqref{eq:pl-infty}`). -/
theorem lem_planar_endpoint_top {F : Type*} [Field F] [Fintype F]
    (G : (Fin 2 → F) → ℝ) (hG : ∀ z, 0 ≤ G z) :
    MeasureTheory.finiteLpNorm ∞ (FiniteFieldIncidence.kakeyaMaximal G) ≤
      (Fintype.card F : ℝ) * MeasureTheory.finiteLpNorm ∞ G := by
  obtain ⟨p, hM, hnorm⟩ := exists_planarLineOp_eq_kakeyaMaximal ∞ G hG
  rw [hM, ← hnorm]
  exact planarLineOp_top_top p _

/-- Combined planar endpoint bounds (`\label{lem:planar-endpoints}`). -/
theorem lem_planar_endpoints {F : Type*} [Field F] [Fintype F]
    (G : (Fin 2 → F) → ℝ) (hG : ∀ z, 0 ≤ G z) :
    MeasureTheory.finiteLpNorm 1 (FiniteFieldIncidence.kakeyaMaximal G) ≤
        ((Fintype.card F : ℝ) + 1) * MeasureTheory.finiteLpNorm 1 G ∧
      MeasureTheory.finiteLpNorm 2 (FiniteFieldIncidence.kakeyaMaximal G) ≤
        Real.sqrt 2 * (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * MeasureTheory.finiteLpNorm 2 G ∧
      MeasureTheory.finiteLpNorm ∞ (FiniteFieldIncidence.kakeyaMaximal G) ≤
        (Fintype.card F : ℝ) * MeasureTheory.finiteLpNorm ∞ G :=
  ⟨lem_planar_endpoint_one G hG, lem_planar_endpoint_two G, lem_planar_endpoint_top G hG⟩

/-- Exponent $\tau(u) = 1/u$ for $1 \le u \le 2$ and $1 - 1/u$ for $2 \le u \le \infty$ from
`Theorem \label{thm:planar-all-u}`. -/
noncomputable def planarTau (u : ℝ≥0∞) : ℝ :=
  if u ≤ 2 then (u⁻¹).toReal else 1 - (u⁻¹).toReal

theorem planarTau_def (u : ℝ≥0∞) :
    planarTau u = if u ≤ 2 then (u⁻¹).toReal else 1 - (u⁻¹).toReal := by
  rw [planarTau]

theorem planarTau_of_le_two {u : ℝ≥0∞} (hu : u ≤ 2) : planarTau u = (u⁻¹).toReal := by
  rw [planarTau_def, ite_eq_left_iff.mpr fun h ↦ absurd hu h]

theorem planarTau_of_two_le {u : ℝ≥0∞} (hu : 2 ≤ u) : planarTau u = 1 - (u⁻¹).toReal := by
  rw [planarTau_def]
  split_ifs with h
  · obtain rfl : u = 2 := le_antisymm h hu; rw [ENNReal.toReal_inv]; norm_num
  · rfl

@[simp]
theorem planarTau_nonneg (u : ℝ≥0∞) : 0 ≤ planarTau u := by
  rw [planarTau_def]
  split_ifs with h
  · exact ENNReal.toReal_nonneg
  · have hu1 : 1 ≤ u := one_le_two.trans (not_le.mp h).le
    have hinv : (u⁻¹).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.mpr hu1)
    linarith

private lemma toReal_two_inv : ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by
  rw [ENNReal.toReal_inv]; norm_num

private lemma two_inv_eq_ofReal_half : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
  rw [← toReal_two_inv, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr two_ne_zero)]

private lemma planarLineOp_le_of_le_two {F : Type*} [Field F] [Fintype F]
    (p : Projectivization F (Fin 2 → F) → (Fin 2 → F)) {u : ℝ≥0∞} (hu : 1 ≤ u) (hu2 : u ≤ 2)
    {K : ℝ} (hK : 0 ≤ K) (hqK : (Fintype.card F : ℝ) + 1 ≤ K * (Fintype.card F : ℝ))
    (f : (Fin 2 → F) → ℂ) :
    MeasureTheory.finiteLpNorm u (planarLineOp p f) ≤
      K ^ (1 - 2 * (1 - (u⁻¹).toReal)) * (Real.sqrt 2) ^ (2 * (1 - (u⁻¹).toReal)) *
        (Fintype.card F : ℝ) ^ planarTau u * MeasureTheory.finiteLpNorm u f := by
  let q : ℝ := Fintype.card F
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hu_inv_top : u⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hu).ne'
  have hx_le_one : (u⁻¹).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.mpr hu)
  have hx_ge_half : 1 / 2 ≤ (u⁻¹).toReal :=
    toReal_two_inv ▸ ENNReal.toReal_mono hu_inv_top (ENNReal.inv_strictAnti.antitone hu2)
  let x : ℝ := (u⁻¹).toReal
  let θ : ℝ := 2 * (1 - x)
  have hθ0 : 0 ≤ θ := by dsimp only [θ, x]; linarith
  have h1θ0 : 0 ≤ 1 - θ := by dsimp only [θ, x]; linarith
  have hθ1 : θ ≤ 1 := sub_nonneg.mp h1θ0
  have hp : u⁻¹ = ENNReal.ofReal (1 - θ) * (1 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹ := by
    rw [inv_one, mul_one, two_inv_eq_ofReal_half, ← ENNReal.ofReal_mul hθ0,
      ← ENNReal.ofReal_add h1θ0 (by positivity)]
    have hlin : (1 - θ) + θ * (1 / 2) = x := by dsimp only [θ]; ring
    rw [hlin, ENNReal.ofReal_toReal hu_inv_top]
  have hinterp := interpolation_inequality (planarLineOp p) le_rfl one_le_two ⟨hθ0, hθ1⟩
    hp hp (by positivity) (sqrt2_rpow_card_nonneg (1 / 2 : ℝ))
    (planarLineOp_one_one p) (planarLineOp_l2_bound p) f
  refine hinterp.trans (mul_le_mul_of_nonneg_right ?_ (MeasureTheory.finiteLpNorm_nonneg u f))
  have hq1 : (q + 1) ^ (1 - θ) ≤ (K * q) ^ (1 - θ) := Real.rpow_le_rpow (by positivity) hqK h1θ0
  have hexp : (1 - θ) + (1 / 2 : ℝ) * θ = x := by dsimp only [θ]; ring
  have hcalc : (q + 1) ^ (1 - θ) * (Real.sqrt 2 * q ^ (1 / 2 : ℝ)) ^ θ ≤
      K ^ (1 - θ) * Real.sqrt 2 ^ θ * q ^ planarTau u := by
    calc (q + 1) ^ (1 - θ) * (Real.sqrt 2 * q ^ (1 / 2 : ℝ)) ^ θ
        ≤ (K * q) ^ (1 - θ) * (Real.sqrt 2 * q ^ (1 / 2 : ℝ)) ^ θ :=
          mul_le_mul_of_nonneg_right hq1 (Real.rpow_nonneg (sqrt2_rpow_card_nonneg (1 / 2 : ℝ)) _)
      _ = (K ^ (1 - θ) * q ^ (1 - θ)) * (Real.sqrt 2 ^ θ * q ^ ((1 / 2 : ℝ) * θ)) := by
          rw [Real.mul_rpow hK hq_pos.le,
            Real.mul_rpow (Real.sqrt_nonneg _) (Real.rpow_nonneg hq_pos.le _),
            ← Real.rpow_mul hq_pos.le]
      _ = (K ^ (1 - θ) * Real.sqrt 2 ^ θ) * (q ^ (1 - θ) * q ^ ((1 / 2 : ℝ) * θ)) := by ring
      _ = K ^ (1 - θ) * Real.sqrt 2 ^ θ * q ^ planarTau u := by
          rw [← Real.rpow_add hq_pos, hexp, planarTau_of_le_two hu2]
  exact hcalc

private lemma planarLineOp_le_of_two_le {F : Type*} [Field F] [Fintype F]
    (p : Projectivization F (Fin 2 → F) → (Fin 2 → F)) {u : ℝ≥0∞} (h2u : 2 ≤ u)
    (f : (Fin 2 → F) → ℂ) :
    MeasureTheory.finiteLpNorm u (planarLineOp p f) ≤
      2 ^ (u⁻¹).toReal * (Fintype.card F : ℝ) ^ planarTau u * MeasureTheory.finiteLpNorm u f := by
  let q : ℝ := Fintype.card F
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hx0 : 0 ≤ (u⁻¹).toReal := ENNReal.toReal_nonneg
  have hx_le_half : (u⁻¹).toReal ≤ 1 / 2 :=
    toReal_two_inv ▸ ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr two_ne_zero)
      (ENNReal.inv_strictAnti.antitone h2u)
  let x : ℝ := (u⁻¹).toReal
  let θ : ℝ := 1 - 2 * x
  have hθ0 : 0 ≤ θ := by dsimp only [θ, x]; linarith
  have h1θ0 : 0 ≤ 1 - θ := by dsimp only [θ, x]; linarith
  have hθ1 : θ ≤ 1 := sub_nonneg.mp h1θ0
  have hp : u⁻¹ = ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (∞ : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.inv_top, mul_zero, add_zero, two_inv_eq_ofReal_half, ← ENNReal.ofReal_mul h1θ0]
    have hlin : (1 - θ) * (1 / 2) = x := by dsimp only [θ]; ring
    rw [hlin, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr (zero_lt_two.trans_le h2u).ne')]
  have hinterp := interpolation_inequality (planarLineOp p) one_le_two le_top ⟨hθ0, hθ1⟩
    hp hp (sqrt2_rpow_card_nonneg (1 / 2 : ℝ)) (by positivity)
    (planarLineOp_l2_bound p) (planarLineOp_top_top p) f
  refine hinterp.trans (mul_le_mul_of_nonneg_right ?_ (MeasureTheory.finiteLpNorm_nonneg u f))
  have hexp2 : (1 / 2 : ℝ) * (1 - θ) = x := by dsimp only [θ]; ring
  have hexpq : x + θ = 1 - x := by dsimp only [θ]; ring
  have hcalc : (Real.sqrt 2 * q ^ (1 / 2 : ℝ)) ^ (1 - θ) * q ^ θ =
      2 ^ (u⁻¹).toReal * q ^ planarTau u := by
    calc (Real.sqrt 2 * q ^ (1 / 2 : ℝ)) ^ (1 - θ) * q ^ θ
        = ((2 : ℝ) ^ ((1 / 2 : ℝ) * (1 - θ)) * q ^ ((1 / 2 : ℝ) * (1 - θ))) * q ^ θ := by
          rw [Real.mul_rpow (Real.sqrt_nonneg _) (Real.rpow_nonneg hq_pos.le _),
            Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hq_pos.le]
      _ = (2 : ℝ) ^ ((1 / 2 : ℝ) * (1 - θ)) * (q ^ ((1 / 2 : ℝ) * (1 - θ)) * q ^ θ) := by ring
      _ = 2 ^ (u⁻¹).toReal * q ^ planarTau u := by
          rw [← Real.rpow_add hq_pos, hexp2, hexpq, planarTau_of_two_le h2u]
  exact hcalc.le

/-- **Planar $\ell^u \to \ell^u$ maximal bound for all finite fields**
(`\label{thm:planar-all-u}`, with sharp universal constant `2 ^ (u⁻¹).toReal` for all `q ≥ 2`
and `1 ≤ u ≤ ∞`). -/
theorem thm_planar_all_u {F : Type*} [Field F] [Fintype F] {u : ℝ≥0∞} (hu : 1 ≤ u)
    (G : (Fin 2 → F) → ℝ) (hG : ∀ z, 0 ≤ G z) :
    MeasureTheory.finiteLpNorm u (FiniteFieldIncidence.kakeyaMaximal G) ≤
      2 ^ (u⁻¹).toReal * (Fintype.card F : ℝ) ^ planarTau u * MeasureTheory.finiteLpNorm u G := by
  obtain ⟨p, hM, hnorm⟩ := exists_planarLineOp_eq_kakeyaMaximal u G hG
  rw [hM, ← hnorm]
  rcases le_total u 2 with hu2 | h2u
  · have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
    refine (planarLineOp_le_of_le_two p hu hu2 zero_le_two (by linarith) _).trans_eq ?_
    let θ : ℝ := 2 * (1 - (u⁻¹).toReal)
    have hexp : (1 - θ) + (1 / 2 : ℝ) * θ = (u⁻¹).toReal := by dsimp only [θ]; ring
    congr 2
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two, hexp]
  · exact planarLineOp_le_of_two_le p h2u _

/-- **Planar $\ell^u \to \ell^u$ maximal bound with constant `Real.sqrt 2`**
(`\label{thm:planar-all-u}`, valid whenever `3 ≤ Fintype.card F ∨ 2 ≤ u`). -/
theorem thm_planar_all_u_sqrt2 {F : Type*} [Field F] [Fintype F] {u : ℝ≥0∞} (hu : 1 ≤ u)
    (hqu : 3 ≤ Fintype.card F ∨ 2 ≤ u) (G : (Fin 2 → F) → ℝ) (hG : ∀ z, 0 ≤ G z) :
    MeasureTheory.finiteLpNorm u (FiniteFieldIncidence.kakeyaMaximal G) ≤
      Real.sqrt 2 * (Fintype.card F : ℝ) ^ planarTau u * MeasureTheory.finiteLpNorm u G := by
  have h_of_two_le : 2 ≤ u → MeasureTheory.finiteLpNorm u (FiniteFieldIncidence.kakeyaMaximal G) ≤
      Real.sqrt 2 * (Fintype.card F : ℝ) ^ planarTau u * MeasureTheory.finiteLpNorm u G := by
    intro h2u
    have hx_le_half : (u⁻¹).toReal ≤ 1 / 2 :=
      toReal_two_inv ▸ ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr two_ne_zero)
        (ENNReal.inv_strictAnti.antitone h2u)
    have hconst : (2 : ℝ) ^ (u⁻¹).toReal ≤ Real.sqrt 2 := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le one_le_two hx_le_half
    refine (thm_planar_all_u hu G hG).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst (by positivity))
      (MeasureTheory.finiteLpNorm_nonneg u G)
  rcases hqu with hq3 | h2u
  · rcases le_total u 2 with hu2 | h2u
    · obtain ⟨p, hM, hnorm⟩ := exists_planarLineOp_eq_kakeyaMaximal u G hG
      rw [hM, ← hnorm]
      have hq3_real : (3 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq3
      have hq_sqrt2 : (Fintype.card F : ℝ) + 1 ≤ Real.sqrt 2 * (Fintype.card F : ℝ) := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow, Real.sq_sqrt zero_le_two]; nlinarith
      refine (planarLineOp_le_of_le_two p hu hu2 (Real.sqrt_nonneg _) hq_sqrt2 _).trans_eq ?_
      congr 2
      rw [← Real.rpow_add (Real.sqrt_pos.mpr zero_lt_two), sub_add_cancel, Real.rpow_one]
    · exact h_of_two_le h2u
  · exact h_of_two_le h2u

private lemma finiteLpNorm_horiz_le_planar {F : Type*} [Field F] [Fintype F] {u : ℝ≥0∞}
    (hu : 1 ≤ u) (F_fun : SymplecticHeisenberg F 1 → ℂ) :
    MeasureTheory.finiteLpNorm u (horizKakeyaMaximal F_fun) ≤
      MeasureTheory.finiteLpNorm u
        (FiniteFieldIncidence.kakeyaMaximal (fiberAggNorm u F_fun)) := by
  rw [← finiteLpNorm_comp_equiv horizDirOneEquiv (zero_lt_one.trans_le hu).ne']
  refine MeasureTheory.finiteLpNorm_mono_of_le fun d ↦ ?_
  rw [Real.norm_of_nonneg (horizKakeyaMaximal_nonneg F_fun d), Function.comp_apply,
    Real.norm_of_nonneg (FiniteFieldIncidence.kakeyaMaximal_nonneg _ _)]
  exact lem_planar_domination hu F_fun d

/-- **Diagonal rank-1 Heisenberg maximal bound for all finite fields** (`\label{thm:diag}`,
with sharp universal constant `2 ^ (u⁻¹).toReal`). -/
theorem thm_diag {F : Type*} [Field F] [Fintype F] {u : ℝ≥0∞} (hu : 1 ≤ u)
    (F_fun : SymplecticHeisenberg F 1 → ℂ) :
    MeasureTheory.finiteLpNorm u (horizKakeyaMaximal F_fun) ≤
      2 ^ (u⁻¹).toReal * (Fintype.card F : ℝ) ^ planarTau u *
        MeasureTheory.finiteLpNorm u F_fun := by
  refine (finiteLpNorm_horiz_le_planar hu F_fun).trans
    ((thm_planar_all_u hu _ (fiberAggNorm_nonneg u F_fun)).trans_eq ?_)
  rw [finiteLpNorm_fiberAggNorm hu F_fun]

/-- **Diagonal rank-1 Heisenberg maximal bound with constant `Real.sqrt 2`**
(`\label{thm:diag}`, valid whenever `3 ≤ Fintype.card F ∨ 2 ≤ u`). -/
theorem thm_diag_sqrt2 {F : Type*} [Field F] [Fintype F] {u : ℝ≥0∞} (hu : 1 ≤ u)
    (hqu : 3 ≤ Fintype.card F ∨ 2 ≤ u) (F_fun : SymplecticHeisenberg F 1 → ℂ) :
    MeasureTheory.finiteLpNorm u (horizKakeyaMaximal F_fun) ≤
      Real.sqrt 2 * (Fintype.card F : ℝ) ^ planarTau u *
        MeasureTheory.finiteLpNorm u F_fun := by
  refine (finiteLpNorm_horiz_le_planar hu F_fun).trans
    ((thm_planar_all_u_sqrt2 hu hqu _ (fiberAggNorm_nonneg u F_fun)).trans_eq ?_)
  rw [finiteLpNorm_fiberAggNorm hu F_fun]

/-- The `ℂ`-linear operator `(T g)(d) = ∑ z ∈ (L d).1, g z` associated to a family of
horizontal lines `L : HorizDir F n → HorizLine F n`. -/
def horizLineOp {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (L : HorizDir F n → HorizLine F n) :
    (SymplecticHeisenberg F n → ℂ) →ₗ[ℂ] (HorizDir F n → ℂ) where
  toFun g d := ∑ z ∈ (L d).1, g z
  map_add' g₁ g₂ := by ext d; simp [Finset.sum_add_distrib]
  map_smul' c g := by ext d; simp [Finset.mul_sum]

@[simp]
theorem horizLineOp_apply {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (L : HorizDir F n → HorizLine F n) (g : SymplecticHeisenberg F n → ℂ) (d : HorizDir F n) :
    horizLineOp L g d = ∑ z ∈ (L d).1, g z := by
  rw [horizLineOp]; rfl

/-- Every horizontal Kakeya maximal function is realized by `horizLineOp L` on `‖f ·‖` for
some choice of horizontal lines `L` with `horizDir (L d) = d`. -/
theorem exists_horizLineFamily_eq_horizKakeyaMaximal {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (f : SymplecticHeisenberg F n → ℂ) :
    ∃ L : HorizDir F n → HorizLine F n,
      (∀ d, horizDir (L d) = d) ∧
        ∀ d, horizLineOp L (fun z ↦ (‖f z‖ : ℂ)) d = (horizKakeyaMaximal f d : ℂ) := by
  classical
  let p : HorizDir F n → SymplecticHeisenberg F n := fun d ↦
    Classical.choose (exists_eq_horizKakeyaMaximal f d)
  have hp : ∀ d, horizKakeyaMaximal f d = ∑ z ∈ horizLineOfDir (p d) d, ‖f z‖ := fun d ↦
    Classical.choose_spec (exists_eq_horizKakeyaMaximal f d)
  refine ⟨fun d ↦ ⟨horizLineOfDir (p d) d, isHorizLine_horizLineOfDir (p d) d⟩,
    fun d ↦ horizDir_mk (p d) d, fun d ↦ ?_⟩
  rw [horizLineOp_apply, ← Complex.ofReal_sum, ← hp d]

/-- `(1, ∞)` bound `‖horizLineOp L g‖_∞ ≤ ‖g‖_1` for any horizontal line family `L`. -/
theorem horizLineOp_one_linfty {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (L : HorizDir F n → HorizLine F n) (g : SymplecticHeisenberg F n → ℂ) :
    MeasureTheory.finiteLpNorm ∞ (horizLineOp L g) ≤ MeasureTheory.finiteLpNorm 1 g := by
  refine (MeasureTheory.finiteLpNorm_top_le_iff
    (MeasureTheory.finiteLpNorm_nonneg 1 g) _).mpr fun d ↦ ?_
  rw [MeasureTheory.finiteLpNorm_one]
  exact (norm_sum_le _ _).trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ norm_nonneg _)

/-- `(∞, ∞)` bound `‖horizLineOp L g‖_∞ ≤ |F| * ‖g‖_∞` for any horizontal line family `L`. -/
theorem horizLineOp_linfty_linfty {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (L : HorizDir F n → HorizLine F n) (g : SymplecticHeisenberg F n → ℂ) :
    MeasureTheory.finiteLpNorm ∞ (horizLineOp L g) ≤
      (Fintype.card F : ℝ) * MeasureTheory.finiteLpNorm ∞ g := by
  refine (MeasureTheory.finiteLpNorm_top_le_iff
    (mul_nonneg (Nat.cast_nonneg _) (MeasureTheory.finiteLpNorm_nonneg ∞ g)) _).mpr fun d ↦ ?_
  calc ‖horizLineOp L g d‖
      ≤ ∑ z ∈ (L d).1, ‖g z‖ := norm_sum_le _ _
    _ ≤ ∑ _z ∈ (L d).1, MeasureTheory.finiteLpNorm ∞ g :=
        Finset.sum_le_sum fun z _ ↦ MeasureTheory.norm_apply_le_finiteLpNorm_top g z
    _ = (Fintype.card F : ℝ) * MeasureTheory.finiteLpNorm ∞ g := by
        rw [Finset.sum_const, card_horizLine_val, nsmul_eq_mul]

/-- `(2, 2)` bound `‖horizLineOp L g‖_2 ≤ √2 |F|^{1/2} ‖g‖_2` for any rank-1 horizontal line
family `L : HorizDir F 1 → HorizLine F 1` with `∀ d, horizDir (L d) = d` (for all `q ≥ 2`). -/
theorem horizLineOp_two_two {F : Type*} [Field F] [Fintype F]
    (L : HorizDir F 1 → HorizLine F 1) (hL : ∀ d, horizDir (L d) = d)
    (g : SymplecticHeisenberg F 1 → ℂ) :
    MeasureTheory.finiteLpNorm 2 (horizLineOp L g) ≤
      Real.sqrt 2 * (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * MeasureTheory.finiteLpNorm 2 g := by
  have hdom : MeasureTheory.finiteLpNorm 2 (horizLineOp L g) ≤
      MeasureTheory.finiteLpNorm 2 (FiniteFieldIncidence.kakeyaMaximal (fiberAggNorm 2 g)) := by
    rw [← finiteLpNorm_comp_equiv horizDirOneEquiv two_ne_zero]
    refine MeasureTheory.finiteLpNorm_mono_of_le fun d ↦ ?_
    rw [Function.comp_apply, Real.norm_of_nonneg (FiniteFieldIncidence.kakeyaMaximal_nonneg _ _)]
    calc ‖horizLineOp L g d‖
        ≤ ∑ z ∈ (L d).1, ‖g z‖ := norm_sum_le _ _
      _ ≤ horizKakeyaMaximal g (horizDir (L d)) := sum_horizLine_le_horizKakeyaMaximal g
      _ = horizKakeyaMaximal g d := by rw [hL d]
      _ ≤ FiniteFieldIncidence.kakeyaMaximal (fiberAggNorm 2 g) (horizDirOneEquiv d) :=
          lem_planar_domination one_le_two g d
  refine hdom.trans ((lem_planar_endpoint_two (fiberAggNorm 2 g)).trans_eq ?_)
  rw [finiteLpNorm_fiberAggNorm one_le_two g]

end PlanarAllU

end Papers.arxiv_2603_02111
