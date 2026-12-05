module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi D'Onofrio, "A scalar
   $c_0$-approximation criterion and gap-coordinate preduals for Lipschitz-free spaces",
   arXiv:2606.22577, https://arxiv.org/abs/2606.22577. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.MetricQuotient
public import TauCeti.Analysis.Normed.Module.Dual.Quotient

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Rat.Encodable
import Mathlib.Topology.Instances.Rat
import TauCeti.Analysis.Normed.Module.Dual.Goldstine

/-!
# Scalar $c_0$-Approximation Criterion

Formalization of Section 2 of D'Onofrio's article, establishing the scalar $c_0$-approximation
criterion for a real Banach space $E$ equipped with a countable norming family
$(f_n)_{n \in \mathbb{N}} \subset E^*$, together with the resulting canonical biduality
$E_{c_0}^{**} \simeq_{\mathrm{li}} E$, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2606_22577.IsScalarNormingFamily`: countable norming family
  $(f_n)_{n \in \mathbb{N}} \subset E^*$ with $\sup_n \|f_n\| \le 1$ and
  $\|x\| = \sup_n |f_n(x)|$.
- `Papers.arxiv_2606_22577.coordMapV`: isometric coordinate embedding
  $V : E \to_{\mathrm{li}} \ell^\infty(\mathbb{N}, \mathbb{R})$,
  $V x = (f_n(x))_{n \in \mathbb{N}}$.
- `Papers.arxiv_2606_22577.predualSumVSharp`: contractive synthesis operator
  $V^\sharp : \ell^1(\mathbb{N}, \mathbb{R}) \to_{\mathrm{L}} E^*$,
  $V^\sharp \xi = \sum_{n=0}^\infty \xi_n f_n$.
- `Papers.arxiv_2606_22577.AtomicPredual` and
  `Papers.arxiv_2606_22577.atomicPredualInclusion`: quotient space
  $Y = \ell^1(\mathbb{N}, \mathbb{R}) / \ker V^\sharp$ and its canonical contractive injection
  into $E^*$.
- `Papers.arxiv_2606_22577.evalMapJ` and `Papers.arxiv_2606_22577.norm_evalMapJ_le_one`:
  contractive canonical evaluation map $J : E \to_{\mathrm{L}} Y^*$.
- `Papers.arxiv_2606_22577.c0Subspace` and `Papers.arxiv_2606_22577.isClosed_c0Subspace`:
  closed $c_0$-subspace $E_{c_0} = \{x \in E : V x \in c_0(\mathbb{N}, \mathbb{R})\}$.
- `Papers.arxiv_2606_22577.restrictionLambda`: canonical restriction map
  $\Lambda : Y \to_{\mathrm{L}} E_{c_0}^*$, $\Lambda(y) = y|_{E_{c_0}}$.
- `Papers.arxiv_2606_22577.scalar_c0_criterion`: equivalence between isometric bijectivity of
  $\Lambda$ and bounded coordinatewise approximation by elements of $E_{c_0}$, with unit-ball
  norm bound and equivalence of coordinatewise and $\sigma(E, Y)$ convergence on bounded
  sequences.
- `Papers.arxiv_2606_22577.bidualIsoOfScalarC0` and
  `Papers.arxiv_2606_22577.bidualIsoOfScalarC0_spec`: canonical linear isometric isomorphism
  $E_{c_0}^{**} \simeq_{\mathrm{li}} E$ induced by $\Lambda^*$ and $J^{-1}$.

## Source correspondence

- `\label{def:scalar-setting}` (`c0_gap_coordinate_article.tex`):
  `IsScalarNormingFamily`, `coordMapV`, `predualSumVSharp`, `AtomicPredual`,
  `atomicPredualInclusion`, `evalMapJ`, `c0Subspace`, `isClosed_c0Subspace`,
  `restrictionLambda`.
- `\label{thm:scalar-c0}` (`c0_gap_coordinate_article.tex`):
  `scalar_c0_criterion` (and component theorems `scalar_c0_criterion_iff`,
  `scalar_c0_criterion_norm_le`, `tendsto_coord_iff_tendsto_atomicPredual`).
- `\label{cor:biduality}` (`c0_gap_coordinate_article.tex`):
  `bidualIsoOfScalarC0`, `bidualIsoOfScalarC0_spec`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped BigOperators

namespace Papers.arxiv_2606_22577

section ScalarSetting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℕ → StrongDual ℝ E}

/-- A countable family $(f_n)_{n \in \mathbb{N}} \subset E^*$ is a *scalar norming family* if
each functional has norm at most $1$ and $\|x\| = \sup_{n \in \mathbb{N}} |f_n(x)|$ for all
$x \in E$. -/
structure IsScalarNormingFamily (f : ℕ → StrongDual ℝ E) : Prop where
  /-- Each functional in the family is contractive. -/
  norm_le_one : ∀ n : ℕ, ‖f n‖ ≤ 1
  /-- The norm on $E$ is recovered as the supremum of coordinate magnitudes. -/
  norm_eq_ciSup : ∀ x : E, ‖x‖ = ⨆ n : ℕ, |f n x|

/-- Definitional unfolding of `IsScalarNormingFamily`. -/
theorem isScalarNormingFamily_def (f : ℕ → StrongDual ℝ E) :
    IsScalarNormingFamily f ↔ (∀ n : ℕ, ‖f n‖ ≤ 1) ∧ ∀ x : E, ‖x‖ = ⨆ n : ℕ, |f n x| :=
  ⟨fun h ↦ ⟨h.norm_le_one, h.norm_eq_ciSup⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Characterization of `IsScalarNormingFamily`. -/
@[simp]
theorem isScalarNormingFamily_iff (f : ℕ → StrongDual ℝ E) :
    IsScalarNormingFamily f ↔ (∀ n : ℕ, ‖f n‖ ≤ 1) ∧ ∀ x : E, ‖x‖ = ⨆ n : ℕ, |f n x| :=
  isScalarNormingFamily_def f

private theorem abs_apply_le_norm_of_norming (hf : IsScalarNormingFamily f) (n : ℕ) (x : E) :
    |f n x| ≤ ‖x‖ := by
  calc |f n x| ≤ ‖f n‖ * ‖x‖ := (f n).le_opNorm x
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (hf.norm_le_one n) (norm_nonneg x)
    _ = ‖x‖ := one_mul _

/-- Canonical isometric embedding
$V : E \to_{\mathrm{li}}[\mathbb{R}] \ell^\infty(\mathbb{N}, \mathbb{R})$ defined by
$V x = (f_n(x))_{n \in \mathbb{N}}$. -/
noncomputable def coordMapV (hf : IsScalarNormingFamily f) :
    E →ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) ⊤ where
  toFun x :=
    ⟨fun n ↦ f n x, memℓp_infty ⟨‖x‖, by
      rintro _ ⟨n, rfl⟩
      exact abs_apply_le_norm_of_norming hf n x⟩⟩
  map_add' x y := by ext n; exact (f n).map_add x y
  map_smul' c x := by ext n; exact (f n).map_smul c x
  norm_map' x := by
    rw [lp.norm_eq_ciSup]
    change (⨆ n : ℕ, |f n x|) = ‖x‖
    exact (hf.norm_eq_ciSup x).symm

/-- Coordinate evaluation of `coordMapV hf`. -/
@[simp]
theorem coordMapV_apply (hf : IsScalarNormingFamily f) (x : E) (n : ℕ) :
    coordMapV hf x n = f n x := by
  dsimp only [coordMapV]; rfl

private theorem summable_norm_lp_one (ξ : lp (fun _ : ℕ ↦ ℝ) 1) :
    Summable (fun n : ℕ ↦ ‖ξ n‖) := by
  simpa using (lp.hasSum_norm (by simp : (0 : ℝ) < (1 : ENNReal).toReal) ξ).summable

private theorem norm_lp_one_eq_tsum (ξ : lp (fun _ : ℕ ↦ ℝ) 1) :
    ‖ξ‖ = ∑' n : ℕ, ‖ξ n‖ := by
  rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]; simp

private theorem summable_smul_family (hf : IsScalarNormingFamily f)
    (ξ : lp (fun _ : ℕ ↦ ℝ) 1) :
    Summable (fun n : ℕ ↦ ξ n • f n) := by
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_norm_lp_one ξ))
  rw [norm_smul]
  calc ‖ξ n‖ * ‖f n‖ ≤ ‖ξ n‖ * 1 := mul_le_mul_of_nonneg_left (hf.norm_le_one n) (norm_nonneg _)
    _ = ‖ξ n‖ := mul_one _

private theorem norm_predualSumVSharp_bound (hf : IsScalarNormingFamily f)
    (ξ : lp (fun _ : ℕ ↦ ℝ) 1) :
    ‖∑' n : ℕ, ξ n • f n‖ ≤ 1 * ‖ξ‖ := by
  have ha : Summable (fun n : ℕ ↦ ‖ξ n‖) := summable_norm_lp_one ξ
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖ξ n • f n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hf.norm_le_one n)) ha
  rw [one_mul]
  calc ‖∑' n : ℕ, ξ n • f n‖
      ≤ ∑' n : ℕ, ‖ξ n • f n‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, ‖ξ n‖ := hnorm_sum.tsum_le_tsum (fun n ↦ by
        rw [norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg _) (hf.norm_le_one n)) ha
    _ = ‖ξ‖ := (norm_lp_one_eq_tsum ξ).symm

/-- Synthesis operator $V^\sharp : \ell^1(\mathbb{N}, \mathbb{R}) \to_{\mathrm{L}}[\mathbb{R}] E^*$
sending $\xi \mapsto \sum_{n=0}^\infty \xi_n f_n$. -/
noncomputable def predualSumVSharp (hf : IsScalarNormingFamily f) :
    lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] StrongDual ℝ E :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ ∑' n : ℕ, ξ n • f n
      map_add' := fun ξ η ↦ by
        have h : (fun n : ℕ ↦ (ξ + η) n • f n) = fun n : ℕ ↦ ξ n • f n + η n • f n := by
          ext n; rw [lp.coeFn_add, Pi.add_apply, add_smul]
        rw [h, (summable_smul_family hf ξ).tsum_add (summable_smul_family hf η)]
      map_smul' := fun c ξ ↦ by
        have h : (fun n : ℕ ↦ (c • ξ) n • f n) = fun n : ℕ ↦ c • (ξ n • f n) := by
          ext n; rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul]
        rw [h, (summable_smul_family hf ξ).tsum_const_smul c]; rfl }
    1
    (norm_predualSumVSharp_bound hf)

/-- Definitional evaluation of `predualSumVSharp hf`. -/
theorem predualSumVSharp_apply (hf : IsScalarNormingFamily f) (ξ : lp (fun _ : ℕ ↦ ℝ) 1) :
    predualSumVSharp hf ξ = ∑' n : ℕ, ξ n • f n := by
  dsimp only [predualSumVSharp]; rfl

/-- Pointwise evaluation of `predualSumVSharp hf ξ` at $x \in E$. -/
@[simp]
theorem predualSumVSharp_apply_apply (hf : IsScalarNormingFamily f)
    (ξ : lp (fun _ : ℕ ↦ ℝ) 1) (x : E) :
    predualSumVSharp hf ξ x = ∑' n : ℕ, ξ n * f n x := by
  rw [predualSumVSharp_apply]
  simpa [smul_eq_mul] using (ContinuousLinearMap.apply ℝ ℝ x).map_tsum (summable_smul_family hf ξ)

/-- `predualSumVSharp hf` is contractive. -/
theorem norm_predualSumVSharp_le_one (hf : IsScalarNormingFamily f) :
    ‖predualSumVSharp hf‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Action of `predualSumVSharp hf` on a single-coordinate sequence `lp.single 1 n c`. -/
@[simp]
theorem predualSumVSharp_single (hf : IsScalarNormingFamily f) (n : ℕ) (c : ℝ) :
    predualSumVSharp hf (lp.single 1 n c) = c • f n := by
  rw [predualSumVSharp_apply, tsum_eq_single n]
  · rw [lp.single_apply_self]
  · intro m hm; rw [lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 1 n c hm, zero_smul]

/-- The kernel of `predualSumVSharp hf` is closed in $\ell^1(\mathbb{N}, \mathbb{R})$. -/
instance instIsClosedKerPredualSumVSharp (hf : IsScalarNormingFamily f) :
    IsClosed (LinearMap.ker (predualSumVSharp hf :
      lp (fun _ : ℕ ↦ ℝ) 1 →ₗ[ℝ] StrongDual ℝ E) : Set (lp (fun _ : ℕ ↦ ℝ) 1)) :=
  ContinuousLinearMap.isClosed_ker (predualSumVSharp hf)

/-- The atomic predual $Y = \ell^1(\mathbb{N}, \mathbb{R}) / \ker V^\sharp$ equipped with the
quotient norm inherited from $\ell^1(\mathbb{N}, \mathbb{R})$. -/
abbrev AtomicPredual (hf : IsScalarNormingFamily f) : Type _ :=
  lp (fun _ : ℕ ↦ ℝ) 1 ⧸
    LinearMap.ker (predualSumVSharp hf : lp (fun _ : ℕ ↦ ℝ) 1 →ₗ[ℝ] StrongDual ℝ E)

/-- Canonical contractive injection $Y \to_{\mathrm{L}}[\mathbb{R}] E^*$ induced by
$V^\sharp : \ell^1(\mathbb{N}, \mathbb{R}) \to_{\mathrm{L}}[\mathbb{R}] E^*$. -/
noncomputable def atomicPredualInclusion (hf : IsScalarNormingFamily f) :
    AtomicPredual hf →L[ℝ] StrongDual ℝ E :=
  (LinearMap.ker (predualSumVSharp hf :
    lp (fun _ : ℕ ↦ ℝ) 1 →ₗ[ℝ] StrongDual ℝ E)).liftQL (predualSumVSharp hf) le_rfl

/-- Evaluation of `atomicPredualInclusion hf` on a quotient class $[\xi]$. -/
@[simp]
theorem atomicPredualInclusion_apply_mk (hf : IsScalarNormingFamily f)
    (ξ : lp (fun _ : ℕ ↦ ℝ) 1) :
    atomicPredualInclusion hf (Submodule.Quotient.mk ξ) = predualSumVSharp hf ξ := by
  dsimp only [atomicPredualInclusion]; rfl

/-- `atomicPredualInclusion hf` is injective. -/
theorem atomicPredualInclusion_injective (hf : IsScalarNormingFamily f) :
    Function.Injective (atomicPredualInclusion hf) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨ξ, rfl⟩ := Submodule.mkQ_surjective _ y
  rw [Submodule.mkQ_apply, atomicPredualInclusion_apply_mk] at hy
  rw [Submodule.mkQ_apply]
  exact (Submodule.Quotient.mk_eq_zero _).mpr hy

/-- `atomicPredualInclusion hf` has operator norm at most $1$. -/
theorem norm_atomicPredualInclusion_le_one (hf : IsScalarNormingFamily f) :
    ‖atomicPredualInclusion hf‖ ≤ 1 := by
  rw [atomicPredualInclusion, Submodule.norm_liftQL]
  exact norm_predualSumVSharp_le_one hf

/-- The range of `atomicPredualInclusion hf` coincides with $V^\sharp(\ell^1)$. -/
theorem range_atomicPredualInclusion (hf : IsScalarNormingFamily f) :
    Set.range (atomicPredualInclusion hf) = Set.range (predualSumVSharp hf) := by
  ext φ
  refine ⟨?_, fun ⟨ξ, hξ⟩ ↦ ⟨Submodule.Quotient.mk ξ, hξ⟩⟩
  rintro ⟨y, rfl⟩
  obtain ⟨ξ, rfl⟩ := Submodule.mkQ_surjective _ y
  exact ⟨ξ, rfl⟩

/-- Canonical evaluation map $J : E \to_{\mathrm{L}}[\mathbb{R}] Y^*$ given by
$J x (y) = y(x)$. -/
noncomputable def evalMapJ (hf : IsScalarNormingFamily f) :
    E →L[ℝ] StrongDual ℝ (AtomicPredual hf) :=
  (ContinuousLinearMap.precomp ℝ (atomicPredualInclusion hf)).comp
    (NormedSpace.inclusionInDoubleDual ℝ E)

/-- Evaluation of `evalMapJ hf x` at $y \in Y$. -/
@[simp]
theorem evalMapJ_apply (hf : IsScalarNormingFamily f) (x : E) (y : AtomicPredual hf) :
    evalMapJ hf x y = atomicPredualInclusion hf y x := by
  dsimp only [evalMapJ]; rfl

/-- The canonical evaluation map `evalMapJ hf` is contractive. -/
theorem norm_evalMapJ_le_one (hf : IsScalarNormingFamily f) :
    ‖evalMapJ hf‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun y ↦ ?_
  rw [evalMapJ_apply, Real.norm_eq_abs]
  calc |atomicPredualInclusion hf y x|
      ≤ ‖atomicPredualInclusion hf y‖ * ‖x‖ := (atomicPredualInclusion hf y).le_opNorm x
    _ ≤ (‖atomicPredualInclusion hf‖ * ‖y‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right ((atomicPredualInclusion hf).le_opNorm y) (norm_nonneg x)
    _ ≤ (1 * ‖y‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (norm_atomicPredualInclusion_le_one hf) (norm_nonneg y))
          (norm_nonneg x)
    _ = ‖x‖ * ‖y‖ := by ring

/-- The $c_0$-subspace $E_{c_0} = \{x \in E : V x \in c_0(\mathbb{N}, \mathbb{R})\}$ of $E$. -/
noncomputable def c0Subspace (hf : IsScalarNormingFamily f) : Submodule ℝ E :=
  Submodule.comap (coordMapV hf).toLinearMap
    (NormedSpace.JohnsonSzankowski.c0Sum (fun _ : ℕ ↦ ℝ))

/-- Membership characterization for `c0Subspace hf`. -/
@[simp]
theorem mem_c0Subspace (hf : IsScalarNormingFamily f) {x : E} :
    x ∈ c0Subspace hf ↔
      coordMapV hf x ∈ NormedSpace.JohnsonSzankowski.c0Sum (fun _ : ℕ ↦ ℝ) := by
  dsimp only [c0Subspace]; rfl

/-- Sequence characterization for `c0Subspace hf`: $x \in E_{c_0}$ iff $|f_n(x)| \to 0$. -/
theorem mem_c0Subspace_iff_tendsto (hf : IsScalarNormingFamily f) {x : E} :
    x ∈ c0Subspace hf ↔ Filter.Tendsto (fun n : ℕ ↦ |f n x|) Filter.atTop (nhds 0) := by
  dsimp only [c0Subspace]; rfl

/-- The subspace $E_{c_0}$ is norm-closed in $E$. -/
theorem isClosed_c0Subspace (hf : IsScalarNormingFamily f) :
    IsClosed (c0Subspace hf : Set E) :=
  (NormedSpace.JohnsonSzankowski.isClosed_c0Sum (fun _ : ℕ ↦ ℝ)).preimage
    (coordMapV hf).continuous

/-- Canonical restriction map $\Lambda : Y \to_{\mathrm{L}}[\mathbb{R}] E_{c_0}^*$ given by
$\Lambda(y) = y|_{E_{c_0}}$. -/
noncomputable def restrictionLambda (hf : IsScalarNormingFamily f) :
    AtomicPredual hf →L[ℝ] StrongDual ℝ (c0Subspace hf) :=
  (ContinuousLinearMap.precomp ℝ (c0Subspace hf).subtypeL).comp (atomicPredualInclusion hf)

/-- Evaluation of `restrictionLambda hf` at $y \in Y$. -/
theorem restrictionLambda_apply (hf : IsScalarNormingFamily f) (y : AtomicPredual hf) :
    restrictionLambda hf y = (atomicPredualInclusion hf y).comp (c0Subspace hf).subtypeL := by
  dsimp only [restrictionLambda]; rfl

/-- Pointwise evaluation of `restrictionLambda hf y` at $u \in E_{c_0}$. -/
@[simp]
theorem restrictionLambda_apply_apply (hf : IsScalarNormingFamily f)
    (y : AtomicPredual hf) (u : c0Subspace hf) :
    restrictionLambda hf y u = atomicPredualInclusion hf y u.1 := by
  dsimp only [restrictionLambda]; rfl

/-- `restrictionLambda hf` has operator norm at most $1$. -/
theorem norm_restrictionLambda_le_one (hf : IsScalarNormingFamily f) :
    ‖restrictionLambda hf‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg y) fun u ↦ ?_
  rw [restrictionLambda_apply_apply, Real.norm_eq_abs]
  calc |atomicPredualInclusion hf y u.1|
      ≤ ‖atomicPredualInclusion hf y‖ * ‖u.1‖ := (atomicPredualInclusion hf y).le_opNorm u.1
    _ ≤ (‖atomicPredualInclusion hf‖ * ‖y‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right ((atomicPredualInclusion hf).le_opNorm y) (norm_nonneg u)
    _ ≤ (1 * ‖y‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (norm_atomicPredualInclusion_le_one hf) (norm_nonneg y))
          (norm_nonneg u)
    _ = ‖y‖ * ‖u‖ := by ring

end ScalarSetting

section ReverseDirection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℕ → StrongDual ℝ E}

private noncomputable def linearIsometryEquivOfBijectiveIsometry
    {G₁ G₂ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
    (T : G₁ →L[ℝ] G₂) (hT : Function.Bijective T ∧ Isometry T) :
    G₁ ≃ₗᵢ[ℝ] G₂ :=
  LinearIsometryEquiv.ofSurjective
    ({ toLinearMap := T.toLinearMap
       norm_map' := (AddMonoidHomClass.isometry_iff_norm T).mp hT.2 } : G₁ →ₗᵢ[ℝ] G₂)
    hT.1.2

private noncomputable def strongDualEquivOfLinearIsometryEquiv
    {G₁ G₂ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
    (e : G₁ ≃ₗᵢ[ℝ] G₂) :
    StrongDual ℝ G₂ ≃ₗᵢ[ℝ] StrongDual ℝ G₁ where
  toFun ψ := ψ.comp e.toContinuousLinearEquiv.toContinuousLinearMap
  invFun φ := φ.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  left_inv ψ := by ext x; simp
  right_inv φ := by ext y; simp
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl
  norm_map' ψ := by
    refine le_antisymm ?_ ?_
    · refine (ψ.opNorm_comp_le _).trans ?_
      have he : ‖e.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
          rw [one_mul]; exact (e.norm_map x).le
      simpa using mul_le_of_le_one_right (norm_nonneg ψ) he
    · refine ContinuousLinearMap.opNorm_le_bound ψ (norm_nonneg _) fun y ↦ ?_
      have hy : ψ y = (ψ.comp e.toContinuousLinearEquiv.toContinuousLinearMap) (e.symm y) := by
        simp
      rw [hy]
      calc ‖(ψ.comp e.toContinuousLinearEquiv.toContinuousLinearMap) (e.symm y)‖
          ≤ ‖ψ.comp e.toContinuousLinearEquiv.toContinuousLinearMap‖ * ‖e.symm y‖ :=
            (ψ.comp _).le_opNorm _
        _ = ‖ψ.comp e.toContinuousLinearEquiv.toContinuousLinearMap‖ * ‖y‖ := by
            rw [e.symm.norm_map]

private noncomputable def c0RangeSubmodule (hf : IsScalarNormingFamily f) :
    Submodule ℝ (NormedSpace.JohnsonSzankowski.c0Sum (fun _ : ℕ ↦ ℝ)) where
  carrier := {w | ∃ u : c0Subspace hf, coordMapV hf u.1 = w.1}
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨u + v, by rw [Submodule.coe_add, map_add, hu, hv]; rfl⟩
  smul_mem' := by
    rintro c _ ⟨u, hu⟩
    exact ⟨c • u, by rw [Submodule.coe_smul, map_smul, hu]; rfl⟩

private noncomputable def coordMapVToRange (hf : IsScalarNormingFamily f) :
    c0Subspace hf ≃ₗᵢ[ℝ] c0RangeSubmodule hf :=
  LinearIsometryEquiv.ofSurjective
    ({ toLinearMap :=
        { toFun := fun u ↦ ⟨⟨coordMapV hf u.1, u.2⟩, ⟨u, rfl⟩⟩
          map_add' := fun u v ↦ Subtype.ext (Subtype.ext ((coordMapV hf).map_add u.1 v.1))
          map_smul' := fun c u ↦ Subtype.ext (Subtype.ext ((coordMapV hf).map_smul c u.1)) }
       norm_map' := fun u ↦ (coordMapV hf).norm_map u.1 } :
      c0Subspace hf →ₗᵢ[ℝ] c0RangeSubmodule hf)
    fun ⟨_, u, hu⟩ ↦ ⟨u, Subtype.ext (Subtype.ext hu)⟩

private theorem ker_predualSumVSharp_le_c0Annihilator (hf : IsScalarNormingFamily f) :
    LinearMap.ker (predualSumVSharp hf : lp (fun _ : ℕ ↦ ℝ) 1 →ₗ[ℝ] StrongDual ℝ E) ≤
      NormedSpace.JohnsonSzankowski.c0Annihilator (c0RangeSubmodule hf) := by
  intro ξ hξ
  rw [NormedSpace.JohnsonSzankowski.mem_c0Annihilator]
  rintro _ ⟨u, hu⟩
  rw [NormedSpace.JohnsonSzankowski.c0RealDualEquiv_apply]
  have h0 : predualSumVSharp hf ξ u.1 = 0 := by
    rw [LinearMap.mem_ker] at hξ
    exact DFunLike.congr_fun hξ u.1
  rw [predualSumVSharp_apply_apply] at h0
  rw [← hu]
  simpa [coordMapV_apply, mul_comm] using h0

private theorem c0Annihilator_le_ker_predualSumVSharp_of_approx
    (hf : IsScalarNormingFamily f)
    (happrox : ∀ x : E, ∃ u : ℕ → c0Subspace hf,
      BddAbove (Set.range fun k ↦ ‖u k‖) ∧
        ∀ n : ℕ, Filter.Tendsto (fun k ↦ f n (u k)) Filter.atTop (nhds (f n x))) :
    NormedSpace.JohnsonSzankowski.c0Annihilator (c0RangeSubmodule hf) ≤
      LinearMap.ker (predualSumVSharp hf : lp (fun _ : ℕ ↦ ℝ) 1 →ₗ[ℝ] StrongDual ℝ E) := by
  intro ξ hξ
  rw [NormedSpace.JohnsonSzankowski.mem_c0Annihilator] at hξ
  rw [LinearMap.mem_ker]
  ext x
  change predualSumVSharp hf ξ x = 0
  rw [predualSumVSharp_apply_apply]
  obtain ⟨u, ⟨M₀, hM₀⟩, hu_lim⟩ := happrox x
  set M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hu_bound : ∀ k : ℕ, ‖(u k).1‖ ≤ M := fun k ↦
    (hM₀ ⟨k, rfl⟩).trans (le_max_left _ _)
  have hterm_zero : ∀ k : ℕ, (∑' n : ℕ, ξ n * f n (u k).1) = 0 := fun k ↦ by
    have hk := hξ ⟨coordMapV hf (u k).1, (u k).2⟩ ⟨u k, rfl⟩
    rw [NormedSpace.JohnsonSzankowski.c0RealDualEquiv_apply] at hk
    simpa [coordMapV_apply, mul_comm] using hk
  have hlim : Filter.Tendsto (fun k : ℕ ↦ ∑' n : ℕ, ξ n * f n (u k).1) Filter.atTop
      (nhds (∑' n : ℕ, ξ n * f n x)) := by
    refine tendsto_tsum_of_dominated_convergence ((summable_norm_lp_one ξ).mul_right M)
      (fun n ↦ tendsto_const_nhds.mul (hu_lim n)) (Filter.Eventually.of_forall fun k n ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |ξ n| * |f n (u k).1|
        ≤ ‖ξ n‖ * ‖(u k).1‖ :=
          mul_le_mul_of_nonneg_left (abs_apply_le_norm_of_norming hf n (u k).1) (abs_nonneg _)
      _ ≤ ‖ξ n‖ * M := mul_le_mul_of_nonneg_left (hu_bound k) (norm_nonneg _)
  simp only [hterm_zero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

private noncomputable def quotientIsoOfSubmoduleEq
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S₁ S₂ : Submodule ℝ G} (hS : S₁ = S₂) :
    (G ⧸ S₁) ≃ₗᵢ[ℝ] (G ⧸ S₂) where
  toLinearEquiv := Submodule.quotEquivOfEq S₁ S₂ hS
  norm_map' q := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective S₁ q
    change ‖S₂.mkQL x‖ = ‖S₁.mkQL x‖
    rw [Submodule.norm_mkQL_apply, Submodule.norm_mkQL_apply, hS]

private theorem restrictionLambda_bijective_and_isometry_of_approx
    (hf : IsScalarNormingFamily f)
    (happrox : ∀ x : E, ∃ u : ℕ → c0Subspace hf,
      BddAbove (Set.range fun k ↦ ‖u k‖) ∧
        ∀ n : ℕ, Filter.Tendsto (fun k ↦ f n (u k)) Filter.atTop (nhds (f n x))) :
    Function.Bijective (restrictionLambda hf) ∧ Isometry (restrictionLambda hf) := by
  have hker :
      LinearMap.ker (predualSumVSharp hf : lp (fun _ : ℕ ↦ ℝ) 1 →ₗ[ℝ] StrongDual ℝ E) =
        NormedSpace.JohnsonSzankowski.c0Annihilator (c0RangeSubmodule hf) :=
    le_antisymm (ker_predualSumVSharp_le_c0Annihilator hf)
      (c0Annihilator_le_ker_predualSumVSharp_of_approx hf happrox)
  let e : AtomicPredual hf ≃ₗᵢ[ℝ] StrongDual ℝ (c0Subspace hf) :=
    ((quotientIsoOfSubmoduleEq hker).trans
      (NormedSpace.JohnsonSzankowski.closedSubmoduleC0DualEquiv
        (c0RangeSubmodule hf))).trans
      (strongDualEquivOfLinearIsometryEquiv (coordMapVToRange hf))
  have heq : (restrictionLambda hf : AtomicPredual hf → StrongDual ℝ (c0Subspace hf)) = e := by
    funext y
    obtain ⟨ξ, rfl⟩ := Submodule.mkQ_surjective _ y
    ext u
    rw [Submodule.mkQ_apply, restrictionLambda_apply_apply, atomicPredualInclusion_apply_mk,
      predualSumVSharp_apply_apply]
    change (∑' n : ℕ, ξ n * f n u.1) =
      (NormedSpace.JohnsonSzankowski.closedSubmoduleC0DualEquiv (c0RangeSubmodule hf))
        (Submodule.Quotient.mk ξ) (coordMapVToRange hf u)
    rw [NormedSpace.JohnsonSzankowski.closedSubmoduleC0DualEquiv_apply_mk,
      NormedSpace.JohnsonSzankowski.c0RealDualEquiv_apply]
    refine tsum_congr fun n ↦ ?_
    change ξ n * f n u.1 = f n u.1 * ξ n
    ring
  rw [heq]
  exact ⟨e.bijective, e.isometry⟩

end ReverseDirection

section ForwardDirection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℕ → StrongDual ℝ E}

private noncomputable def finsetPairsToLpOne (s : Finset (ℕ × ℚ)) : lp (fun _ : ℕ ↦ ℝ) 1 :=
  ∑ p ∈ s, lp.single 1 p.1 (p.2 : ℝ)

private theorem denseRange_finsetPairsToLpOne :
    DenseRange finsetPairsToLpOne := by
  rw [Metric.denseRange_iff]
  intro ξ r hr
  have hsum : HasSum (fun n : ℕ ↦ lp.single 1 n (ξ n)) ξ :=
    lp.hasSum_single (by decide : (1 : ENNReal) ≠ ⊤) ξ
  rw [HasSum, Metric.tendsto_nhds] at hsum
  obtain ⟨s, hs⟩ := (hsum (r / 2) (by positivity)).exists
  have hrat : ∀ n : s, ∃ q : ℚ, ‖(q : ℝ) - ξ n.1‖ < r / (2 * (s.card + 1 : ℝ)) := fun n ↦ by
    have hpos : 0 < r / (2 * (s.card + 1 : ℝ)) := by positivity
    obtain ⟨q, hq⟩ := Metric.denseRange_iff.mp Rat.denseRange_cast (ξ n.1) _ hpos
    rw [dist_comm, dist_eq_norm] at hq
    exact ⟨q, hq⟩
  choose q hq using hrat
  let pairs : Finset (ℕ × ℚ) := s.attach.image fun n : s ↦ (n.1, q n)
  have hinj : Set.InjOn (fun n : s ↦ (n.1, q n)) (s.attach : Set s) := fun a _ b _ hab ↦
    Subtype.ext (Prod.mk.inj hab).1
  have hpairs_sum : finsetPairsToLpOne pairs = ∑ n ∈ s.attach, lp.single 1 n.1 (q n : ℝ) := by
    dsimp only [finsetPairsToLpOne, pairs]
    exact Finset.sum_image hinj
  refine ⟨pairs, ?_⟩
  rw [dist_comm, dist_eq_norm]
  have h1 : ‖finsetPairsToLpOne pairs - ∑ n ∈ s, lp.single 1 n (ξ n)‖ < r / 2 := by
    rw [hpairs_sum, ← Finset.sum_attach s (fun n ↦ lp.single 1 n (ξ n)), ← Finset.sum_sub_distrib]
    have hterm :
        (∑ n ∈ s.attach, (lp.single 1 n.1 (q n : ℝ) - lp.single 1 n.1 (ξ n.1))) =
          ∑ n ∈ s.attach, lp.single (E := fun _ : ℕ ↦ ℝ) 1 n.1 ((q n : ℝ) - ξ n.1) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← lp.single_sub (E := fun _ : ℕ ↦ ℝ) 1 n.1 (q n : ℝ) (ξ n.1)]
    rw [hterm]
    calc ‖∑ n ∈ s.attach, lp.single (E := fun _ : ℕ ↦ ℝ) 1 n.1 ((q n : ℝ) - ξ n.1)‖
        ≤ ∑ n ∈ s.attach, ‖lp.single (E := fun _ : ℕ ↦ ℝ) 1 n.1 ((q n : ℝ) - ξ n.1)‖ :=
          norm_sum_le _ _
      _ = ∑ n ∈ s.attach, ‖(q n : ℝ) - ξ n.1‖ :=
          Finset.sum_congr rfl fun n _ ↦
            lp.norm_single (E := fun _ : ℕ ↦ ℝ) one_pos n.1 ((q n : ℝ) - ξ n.1)
      _ ≤ ∑ _n ∈ s.attach, r / (2 * (s.card + 1 : ℝ)) :=
          Finset.sum_le_sum fun n _ ↦ (hq n).le
      _ = (s.card : ℝ) * (r / (2 * (s.card + 1 : ℝ))) := by simp
      _ < r / 2 := by
          have hpos : 0 < 2 * ((s.card : ℝ) + 1) := by positivity
          rw [mul_div_assoc', div_lt_div_iff₀ hpos zero_lt_two]
          nlinarith
  have h2 : dist (∑ n ∈ s, lp.single 1 n (ξ n)) ξ < r / 2 := hs
  rw [dist_eq_norm] at h2
  calc ‖finsetPairsToLpOne pairs - ξ‖
      ≤ ‖finsetPairsToLpOne pairs - ∑ n ∈ s, lp.single 1 n (ξ n)‖ +
          ‖(∑ n ∈ s, lp.single 1 n (ξ n)) - ξ‖ := by
        rw [← sub_add_sub_cancel (finsetPairsToLpOne pairs) (∑ n ∈ s, lp.single 1 n (ξ n)) ξ]
        exact norm_add_le _ _
    _ < r / 2 + r / 2 := add_lt_add h1 h2
    _ = r := add_halves r

private noncomputable def radialRetract {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (y : G) : G :=
  if ‖y‖ ≤ 1 then y else ‖y‖⁻¹ • y

private theorem norm_radialRetract_le_one {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (y : G) : ‖radialRetract y‖ ≤ 1 := by
  dsimp only [radialRetract]
  split_ifs with hy
  · exact hy
  · have hpos : 0 < ‖y‖ := lt_trans zero_lt_one (not_le.mp hy)
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']

private theorem norm_radialRetract_sub_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (y z : G) (hz : ‖z‖ ≤ 1) : ‖radialRetract y - z‖ ≤ 2 * ‖y - z‖ := by
  dsimp only [radialRetract]
  split_ifs with hy
  · linarith [norm_nonneg (y - z)]
  · have hpos : 0 < ‖y‖ := lt_trans zero_lt_one (not_le.mp hy)
    have hdiff : ‖y‖ - 1 ≤ ‖y - z‖ := by linarith [norm_sub_norm_le y z]
    have hstep : ‖‖y‖⁻¹ • y - y‖ = ‖y‖ - 1 := by
      have hvec : ‖y‖⁻¹ • y - y = (‖y‖⁻¹ - 1) • y := by rw [sub_smul, one_smul]
      rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_nonpos]
      · field_simp [hpos.ne']; ring
      · rw [sub_nonpos, inv_le_one₀ hpos]; exact (not_le.mp hy).le
    calc ‖‖y‖⁻¹ • y - z‖
        ≤ ‖‖y‖⁻¹ • y - y‖ + ‖y - z‖ := by
          rw [← sub_add_sub_cancel (‖y‖⁻¹ • y) y z]; exact norm_add_le _ _
      _ = (‖y‖ - 1) + ‖y - z‖ := by rw [hstep]
      _ ≤ 2 * ‖y - z‖ := by linarith

private theorem exists_countable_dense_unit_ball (hf : IsScalarNormingFamily f) :
    ∃ ySeq : ℕ → AtomicPredual hf,
      (∀ j : ℕ, ‖ySeq j‖ ≤ 1) ∧
        ∀ y : AtomicPredual hf, ‖y‖ ≤ 1 → ∀ ε : ℝ, 0 < ε → ∃ j : ℕ, ‖ySeq j - y‖ < ε := by
  let q : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] AtomicPredual hf :=
    (LinearMap.ker (predualSumVSharp hf :
      lp (fun _ : ℕ ↦ ℝ) 1 →ₗ[ℝ] StrongDual ℝ E)).mkQL
  let phi : Finset (ℕ × ℚ) → AtomicPredual hf := fun s ↦ radialRetract (q (finsetPairsToLpOne s))
  obtain ⟨ySeq, hySeq_eq⟩ :=
    (Set.countable_range phi).exists_eq_range ⟨phi ∅, ⟨∅, rfl⟩⟩
  refine ⟨ySeq, fun j ↦ ?_, fun y hy ε hε ↦ ?_⟩
  · have hj : ySeq j ∈ Set.range phi := by rw [hySeq_eq]; exact ⟨j, rfl⟩
    obtain ⟨s, hs⟩ := hj
    rw [← hs]; exact norm_radialRetract_le_one _
  · have hdense : DenseRange (fun s : Finset (ℕ × ℚ) ↦ q (finsetPairsToLpOne s)) :=
      (Submodule.mkQ_surjective _).denseRange.comp denseRange_finsetPairsToLpOne q.continuous
    obtain ⟨s, hs⟩ := Metric.denseRange_iff.mp hdense y (ε / 2) (by positivity)
    rw [dist_comm, dist_eq_norm] at hs
    have hmem : phi s ∈ Set.range ySeq := by rw [← hySeq_eq]; exact ⟨s, rfl⟩
    obtain ⟨j, hj_eq⟩ := hmem
    refine ⟨j, ?_⟩
    rw [hj_eq]
    calc ‖radialRetract (q (finsetPairsToLpOne s)) - y‖
        ≤ 2 * ‖q (finsetPairsToLpOne s) - y‖ := norm_radialRetract_sub_le _ y hy
      _ < 2 * (ε / 2) := mul_lt_mul_of_pos_left hs zero_lt_two
      _ = ε := mul_div_cancel₀ ε two_ne_zero

private theorem exists_approx_norm_le_of_restrictionLambda_iso
    (hf : IsScalarNormingFamily f)
    (hJ : Function.Bijective (evalMapJ hf) ∧ Isometry (evalMapJ hf))
    (hΛ : Function.Bijective (restrictionLambda hf) ∧ Isometry (restrictionLambda hf))
    (x : E) :
    ∃ u : ℕ → c0Subspace hf,
      (∀ k : ℕ, ‖u k‖ ≤ ‖x‖) ∧
        ∀ n : ℕ, Filter.Tendsto (fun k ↦ f n (u k)) Filter.atTop (nhds (f n x)) := by
  let eJ := linearIsometryEquivOfBijectiveIsometry (evalMapJ hf) hJ
  let eΛ := linearIsometryEquivOfBijectiveIsometry (restrictionLambda hf) hΛ
  let eDualΛ := strongDualEquivOfLinearIsometryEquiv eΛ
  let xTilde : StrongDual ℝ (StrongDual ℝ (c0Subspace hf)) := eDualΛ.symm (eJ x)
  have hxTilde_norm : ‖xTilde‖ = ‖x‖ := by
    dsimp only [xTilde]; rw [eDualΛ.symm.norm_map, eJ.norm_map]
  have hxTilde_mem :
      WeakDual.toStrongDual.symm xTilde ∈
        closure (NormedSpace.inclusionInDoubleDualWeak ℝ (c0Subspace hf) ''
          (toWeakSpace ℝ (c0Subspace hf) '' closedBall (0 : c0Subspace hf) ‖x‖)) := by
    rw [NormedSpace.closure_image_inclusionInDoubleDualWeak_closedBall ℝ (c0Subspace hf) 0 ‖x‖,
      Set.mem_preimage, LinearEquiv.apply_symm_apply, map_zero, mem_closedBall_zero_iff]
    exact hxTilde_norm.le
  obtain ⟨ySeq, _, hySeq_dense⟩ := exists_countable_dense_unit_ball hf
  have hstep : ∀ k : ℕ, ∃ uk : c0Subspace hf,
      ‖uk‖ ≤ ‖x‖ ∧
        ∀ j ∈ Finset.range (k + 1),
          |evalMapJ hf uk.1 (ySeq j) - evalMapJ hf x (ySeq j)| < 1 / (k + 1 : ℝ) := by
    intro k
    let U : Set (WeakDual ℝ (StrongDual ℝ (c0Subspace hf))) :=
      ⋂ j ∈ Finset.range (k + 1),
        {φ : WeakDual ℝ (StrongDual ℝ (c0Subspace hf)) |
          |φ (restrictionLambda hf (ySeq j)) - xTilde (restrictionLambda hf (ySeq j))| <
            1 / (k + 1 : ℝ)}
    have hU_open : IsOpen U :=
      isOpen_biInter_finset fun j _ ↦
        isOpen_lt
          ((WeakDual.eval_continuous (restrictionLambda hf (ySeq j))).sub continuous_const).norm
          continuous_const
    have hxTilde_U : WeakDual.toStrongDual.symm xTilde ∈ U := by
      dsimp only [U]
      rw [Set.mem_iInter₂]
      intro j _
      change |(WeakDual.toStrongDual.symm xTilde) (restrictionLambda hf (ySeq j)) -
        xTilde (restrictionLambda hf (ySeq j))| < 1 / (k + 1 : ℝ)
      have hself : (WeakDual.toStrongDual.symm xTilde) (restrictionLambda hf (ySeq j)) =
          xTilde (restrictionLambda hf (ySeq j)) := rfl
      rw [hself, sub_self, abs_zero]
      positivity
    obtain ⟨_, hmemU, _, ⟨uk, huk, rfl⟩, rfl⟩ :=
      mem_closure_iff.mp hxTilde_mem U hU_open hxTilde_U
    rw [mem_closedBall_zero_iff] at huk
    refine ⟨uk, huk, fun j hj ↦ ?_⟩
    rw [Set.mem_iInter₂] at hmemU
    have hj_ineq : |(NormedSpace.inclusionInDoubleDualWeak ℝ (c0Subspace hf)
        (toWeakSpace ℝ (c0Subspace hf) uk)) (restrictionLambda hf (ySeq j)) -
        xTilde (restrictionLambda hf (ySeq j))| < 1 / (k + 1 : ℝ) := hmemU j hj
    have h1 : (NormedSpace.inclusionInDoubleDualWeak ℝ (c0Subspace hf)
        (toWeakSpace ℝ (c0Subspace hf) uk)) (restrictionLambda hf (ySeq j)) =
        evalMapJ hf uk.1 (ySeq j) := by
      rw [NormedSpace.inclusionInDoubleDualWeak_apply, LinearEquiv.symm_apply_apply,
        StrongDual.toWeakDual_apply, NormedSpace.dual_def]
      rfl
    have h2 : xTilde (restrictionLambda hf (ySeq j)) = evalMapJ hf x (ySeq j) :=
      DFunLike.congr_fun (eDualΛ.apply_symm_apply (eJ x)) (ySeq j)
    rwa [h1, h2] at hj_ineq
  choose u hu_norm hu_close using hstep
  refine ⟨u, hu_norm, fun n ↦ ?_⟩
  have hweak : ∀ y : AtomicPredual hf,
      Filter.Tendsto (fun k : ℕ ↦ evalMapJ hf (u k).1 y) Filter.atTop
        (nhds (evalMapJ hf x y)) := by
    intro y
    by_cases hy0 : y = 0
    · subst hy0; simp only [map_zero, tendsto_const_nhds]
    · rw [Metric.tendsto_atTop]
      intro ε hε
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      let yUnit : AtomicPredual hf := ‖y‖⁻¹ • y
      have hyUnit_norm : ‖yUnit‖ ≤ 1 := by
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hy_pos, inv_mul_cancel₀ hy_pos.ne']
      have hM_pos : 0 < ‖x‖ + 1 := by positivity
      obtain ⟨j, hj⟩ := hySeq_dense yUnit hyUnit_norm (ε / (3 * ‖y‖ * (‖x‖ + 1))) (by positivity)
      obtain ⟨N, hN⟩ := exists_nat_gt (3 * ‖y‖ / ε)
      refine ⟨max j N, fun k hk ↦ ?_⟩
      have hjk : j ∈ Finset.range (k + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (le_max_left _ _) hk))
      have hNk : (N : ℝ) ≤ k := Nat.cast_le.mpr (le_trans (le_max_right _ _) hk)
      have hk_pos : (0 : ℝ) < k + 1 := by positivity
      have hscale : ∀ w : E, evalMapJ hf w y = ‖y‖ * evalMapJ hf w yUnit := fun w ↦ by
        dsimp only [yUnit]
        rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hy_pos.ne', one_mul]
      have hbound_w : ∀ w : E, ‖w‖ ≤ ‖x‖ →
          |evalMapJ hf w (ySeq j - yUnit)| ≤ (‖x‖ + 1) * ‖ySeq j - yUnit‖ := fun w hw ↦ by
        calc |evalMapJ hf w (ySeq j - yUnit)|
            ≤ ‖evalMapJ hf w‖ * ‖ySeq j - yUnit‖ := (evalMapJ hf w).le_opNorm _
          _ ≤ (1 * ‖w‖) * ‖ySeq j - yUnit‖ :=
              mul_le_mul_of_nonneg_right
                ((evalMapJ hf).le_opNorm w |>.trans
                  (mul_le_mul_of_nonneg_right (norm_evalMapJ_le_one hf) (norm_nonneg w)))
                (norm_nonneg _)
          _ ≤ (‖x‖ + 1) * ‖ySeq j - yUnit‖ := by
              nlinarith [norm_nonneg (ySeq j - yUnit)]
      have hdiff_unit : |evalMapJ hf (u k).1 yUnit - evalMapJ hf x yUnit| < ε / ‖y‖ := by
        have htri :
            |evalMapJ hf (u k).1 yUnit - evalMapJ hf x yUnit| ≤
              |evalMapJ hf (u k).1 (ySeq j - yUnit)| +
                |evalMapJ hf (u k).1 (ySeq j) - evalMapJ hf x (ySeq j)| +
                |evalMapJ hf x (ySeq j - yUnit)| := by
          have hid :
              evalMapJ hf (u k).1 yUnit - evalMapJ hf x yUnit =
                -(evalMapJ hf (u k).1 (ySeq j - yUnit)) +
                  (evalMapJ hf (u k).1 (ySeq j) - evalMapJ hf x (ySeq j)) +
                  evalMapJ hf x (ySeq j - yUnit) := by
            simp only [map_sub]; ring
          rw [hid]
          calc |-(evalMapJ hf (u k).1 (ySeq j - yUnit)) +
                  (evalMapJ hf (u k).1 (ySeq j) - evalMapJ hf x (ySeq j)) +
                  evalMapJ hf x (ySeq j - yUnit)|
              ≤ |-(evalMapJ hf (u k).1 (ySeq j - yUnit)) +
                  (evalMapJ hf (u k).1 (ySeq j) - evalMapJ hf x (ySeq j))| +
                  |evalMapJ hf x (ySeq j - yUnit)| := abs_add_le _ _
            _ ≤ (|-(evalMapJ hf (u k).1 (ySeq j - yUnit))| +
                  |evalMapJ hf (u k).1 (ySeq j) - evalMapJ hf x (ySeq j)|) +
                  |evalMapJ hf x (ySeq j - yUnit)| := by gcongr; exact abs_add_le _ _
            _ = |evalMapJ hf (u k).1 (ySeq j - yUnit)| +
                  |evalMapJ hf (u k).1 (ySeq j) - evalMapJ hf x (ySeq j)| +
                  |evalMapJ hf x (ySeq j - yUnit)| := by rw [abs_neg]
        have h_err1 : (‖x‖ + 1) * ‖ySeq j - yUnit‖ < ε / (3 * ‖y‖) := by
          have := mul_lt_mul_of_pos_left hj hM_pos
          have hcalc : (‖x‖ + 1) * (ε / (3 * ‖y‖ * (‖x‖ + 1))) = ε / (3 * ‖y‖) := by
            field_simp [hM_pos.ne', hy_pos.ne']
          linarith
        have h_err2 : 1 / (k + 1 : ℝ) < ε / (3 * ‖y‖) := by
          rw [div_lt_div_iff₀ hk_pos (by positivity)]
          rw [div_lt_iff₀ hε] at hN
          nlinarith
        have hsum_eps : ε / (3 * ‖y‖) + ε / (3 * ‖y‖) + ε / (3 * ‖y‖) = ε / ‖y‖ := by ring
        linarith [hbound_w (u k).1 (hu_norm k), hbound_w x le_rfl, hu_close k j hjk]
      rw [Real.dist_eq, hscale (u k).1, hscale x, ← mul_sub, abs_mul, abs_of_pos hy_pos]
      calc ‖y‖ * |evalMapJ hf (u k).1 yUnit - evalMapJ hf x yUnit|
          < ‖y‖ * (ε / ‖y‖) := mul_lt_mul_of_pos_left hdiff_unit hy_pos
        _ = ε := mul_div_cancel₀ ε hy_pos.ne'
  let yn : AtomicPredual hf := Submodule.Quotient.mk (lp.single 1 n 1)
  have hyn : ∀ w : E, evalMapJ hf w yn = f n w := fun w ↦ by
    dsimp only [yn]
    rw [evalMapJ_apply, atomicPredualInclusion_apply_mk, predualSumVSharp_single, one_smul]
  simpa only [hyn] using hweak yn

end ForwardDirection

section MainCriterion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℕ → StrongDual ℝ E}

/-- Weak-topology convergence equivalence on bounded sequences (`thm:scalar-c0`, final part):
on any norm-bounded sequence $(z_k)_{k \in \mathbb{N}} \subset E$, coordinatewise convergence
$f_n(z_k) \to f_n(z_0)$ for every $n \in \mathbb{N}$ is equivalent to $\sigma(E, Y)$-convergence
$y(z_k) \to y(z_0)$ for every $y \in Y$. -/
theorem tendsto_coord_iff_tendsto_atomicPredual (hf : IsScalarNormingFamily f)
    (z : ℕ → E) (z₀ : E) (hbdd : ∃ M : ℝ, ∀ k : ℕ, ‖z k‖ ≤ M) :
    (∀ n : ℕ, Filter.Tendsto (fun k : ℕ ↦ f n (z k)) Filter.atTop (nhds (f n z₀))) ↔
      ∀ y : AtomicPredual hf,
        Filter.Tendsto (fun k : ℕ ↦ atomicPredualInclusion hf y (z k))
          Filter.atTop (nhds (atomicPredualInclusion hf y z₀)) := by
  constructor
  · intro hcoord y
    obtain ⟨ξ, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨M₀, hM₀⟩ := hbdd
    set B : ℝ := max (max M₀ ‖z₀‖) 0
    have hB_nonneg : 0 ≤ B := le_max_right _ _
    have hz_bound : ∀ k : ℕ, ‖z k‖ ≤ B := fun k ↦
      (hM₀ k).trans ((le_max_left _ _).trans (le_max_left _ _))
    simp only [Submodule.mkQ_apply, atomicPredualInclusion_apply_mk, predualSumVSharp_apply_apply]
    refine tendsto_tsum_of_dominated_convergence ((summable_norm_lp_one ξ).mul_right B)
      (fun n ↦ tendsto_const_nhds.mul (hcoord n)) (Filter.Eventually.of_forall fun k n ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |ξ n| * |f n (z k)|
        ≤ ‖ξ n‖ * ‖z k‖ :=
          mul_le_mul_of_nonneg_left (abs_apply_le_norm_of_norming hf n (z k)) (abs_nonneg _)
      _ ≤ ‖ξ n‖ * B := mul_le_mul_of_nonneg_left (hz_bound k) (norm_nonneg _)
  · intro hweak n
    let yn : AtomicPredual hf := Submodule.Quotient.mk (lp.single 1 n 1)
    have hyn : ∀ w : E, atomicPredualInclusion hf yn w = f n w := fun w ↦ by
      dsimp only [yn]
      rw [atomicPredualInclusion_apply_mk, predualSumVSharp_single, one_smul]
    simpa only [hyn] using hweak yn

/-- Equivalence `(i) ↔ (ii)` of the scalar $c_0$-approximation criterion (`thm:scalar-c0`). -/
theorem scalar_c0_criterion_iff (hf : IsScalarNormingFamily f)
    (hJ : Function.Bijective (evalMapJ hf) ∧ Isometry (evalMapJ hf)) :
    (Function.Bijective (restrictionLambda hf) ∧ Isometry (restrictionLambda hf)) ↔
      ∀ x : E, ∃ u : ℕ → c0Subspace hf,
        BddAbove (Set.range fun k ↦ ‖u k‖) ∧
          ∀ n : ℕ, Filter.Tendsto (fun k ↦ f n (u k)) Filter.atTop (nhds (f n x)) := by
  constructor
  · intro hΛ x
    obtain ⟨u, hu_norm, hu_lim⟩ :=
      exists_approx_norm_le_of_restrictionLambda_iso hf hJ hΛ x
    refine ⟨u, ⟨‖x‖, ?_⟩, hu_lim⟩
    rintro _ ⟨k, rfl⟩
    exact hu_norm k
  · exact restrictionLambda_bijective_and_isometry_of_approx hf

/-- Unit-ball norm bound in the scalar $c_0$-approximation criterion (`thm:scalar-c0`):
when $\Lambda : Y \to_{\mathrm{L}}[\mathbb{R}] E_{c_0}^*$ is an isometric isomorphism, every
$x \in E$ is the coordinatewise limit of a sequence $(u_k)_{k \in \mathbb{N}} \subset E_{c_0}$
with $\|u_k\| \le \|x\|$ for all $k$. -/
theorem scalar_c0_criterion_norm_le (hf : IsScalarNormingFamily f)
    (hJ : Function.Bijective (evalMapJ hf) ∧ Isometry (evalMapJ hf))
    (hΛ : Function.Bijective (restrictionLambda hf) ∧ Isometry (restrictionLambda hf))
    (x : E) :
    ∃ u : ℕ → c0Subspace hf,
      (∀ k : ℕ, ‖u k‖ ≤ ‖x‖) ∧
        ∀ n : ℕ, Filter.Tendsto (fun k ↦ f n (u k)) Filter.atTop (nhds (f n x)) :=
  exists_approx_norm_le_of_restrictionLambda_iso hf hJ hΛ x

/-- **Scalar $c_0$-approximation criterion** (`thm:scalar-c0`): assuming
$J : E \to_{\mathrm{L}}[\mathbb{R}] Y^*$ is an isometric isomorphism, the restriction map
$\Lambda : Y \to_{\mathrm{L}}[\mathbb{R}] E_{c_0}^*$ is an isometric isomorphism if and only if
every $x \in E$ is the coordinatewise limit along $(f_n)_{n \in \mathbb{N}}$ of a norm-bounded
sequence in $E_{c_0}$; moreover, the approximating sequence can be chosen inside the closed ball
of radius $\|x\|$, and on bounded sequences coordinatewise convergence along $(f_n)$ coincides
with $\sigma(E, Y)$-convergence. -/
theorem scalar_c0_criterion (hf : IsScalarNormingFamily f)
    (hJ : Function.Bijective (evalMapJ hf) ∧ Isometry (evalMapJ hf)) :
    ((Function.Bijective (restrictionLambda hf) ∧ Isometry (restrictionLambda hf)) ↔
      ∀ x : E, ∃ u : ℕ → c0Subspace hf,
        BddAbove (Set.range fun k ↦ ‖u k‖) ∧
          ∀ n : ℕ, Filter.Tendsto (fun k ↦ f n (u k)) Filter.atTop (nhds (f n x))) ∧
    ((Function.Bijective (restrictionLambda hf) ∧ Isometry (restrictionLambda hf)) →
      ∀ x : E, ∃ u : ℕ → c0Subspace hf,
        (∀ k : ℕ, ‖u k‖ ≤ ‖x‖) ∧
          ∀ n : ℕ, Filter.Tendsto (fun k ↦ f n (u k)) Filter.atTop (nhds (f n x))) ∧
    (∀ (z : ℕ → E) (z₀ : E), (∃ M : ℝ, ∀ k : ℕ, ‖z k‖ ≤ M) →
      ((∀ n : ℕ, Filter.Tendsto (fun k ↦ f n (z k)) Filter.atTop (nhds (f n z₀))) ↔
        ∀ y : AtomicPredual hf,
          Filter.Tendsto (fun k ↦ atomicPredualInclusion hf y (z k))
            Filter.atTop (nhds (atomicPredualInclusion hf y z₀)))) :=
  ⟨scalar_c0_criterion_iff hf hJ,
   scalar_c0_criterion_norm_le hf hJ,
   tendsto_coord_iff_tendsto_atomicPredual hf⟩

/-- Canonical linear isometric isomorphism $E_{c_0}^{**} \simeq_{\mathrm{li}}[\mathbb{R}] E$
(`cor:biduality`) constructed from $\Lambda^* : E_{c_0}^{**} \simeq_{\mathrm{li}} Y^*$ and
$J^{-1} : Y^* \simeq_{\mathrm{li}} E$. -/
noncomputable def bidualIsoOfScalarC0 (hf : IsScalarNormingFamily f)
    (hJ : Function.Bijective (evalMapJ hf) ∧ Isometry (evalMapJ hf))
    (hΛ : Function.Bijective (restrictionLambda hf) ∧ Isometry (restrictionLambda hf)) :
    StrongDual ℝ (StrongDual ℝ (c0Subspace hf)) ≃ₗᵢ[ℝ] E :=
  (strongDualEquivOfLinearIsometryEquiv
    (linearIsometryEquivOfBijectiveIsometry (restrictionLambda hf) hΛ)).trans
    (linearIsometryEquivOfBijectiveIsometry (evalMapJ hf) hJ).symm

/-- Canonical characterization of `bidualIsoOfScalarC0` (`cor:biduality`): for every
$\Phi \in E_{c_0}^{**}$, $J(\mathrm{bidualIsoOfScalarC0}(\Phi)) = \Phi \circ \Lambda$, and
for every $u \in E_{c_0}$, $\mathrm{bidualIsoOfScalarC0}(\kappa_{E_{c_0}}(u)) = u$. -/
theorem bidualIsoOfScalarC0_spec (hf : IsScalarNormingFamily f)
    (hJ : Function.Bijective (evalMapJ hf) ∧ Isometry (evalMapJ hf))
    (hΛ : Function.Bijective (restrictionLambda hf) ∧ Isometry (restrictionLambda hf)) :
    (∀ Φ : StrongDual ℝ (StrongDual ℝ (c0Subspace hf)),
      evalMapJ hf (bidualIsoOfScalarC0 hf hJ hΛ Φ) = Φ.comp (restrictionLambda hf)) ∧
    (∀ u : c0Subspace hf,
      bidualIsoOfScalarC0 hf hJ hΛ
        (NormedSpace.inclusionInDoubleDual ℝ (c0Subspace hf) u) = u.1) := by
  let eJ := linearIsometryEquivOfBijectiveIsometry (evalMapJ hf) hJ
  let eΛ := linearIsometryEquivOfBijectiveIsometry (restrictionLambda hf) hΛ
  have h1 : ∀ Φ : StrongDual ℝ (StrongDual ℝ (c0Subspace hf)),
      evalMapJ hf (bidualIsoOfScalarC0 hf hJ hΛ Φ) = Φ.comp (restrictionLambda hf) := fun Φ ↦ by
    change eJ (eJ.symm ((strongDualEquivOfLinearIsometryEquiv eΛ) Φ)) =
      Φ.comp (restrictionLambda hf)
    rw [eJ.apply_symm_apply]
    rfl
  refine ⟨h1, fun u ↦ hJ.1.1 ?_⟩
  rw [h1]
  ext y
  rfl

end MainCriterion

end Papers.arxiv_2606_22577
