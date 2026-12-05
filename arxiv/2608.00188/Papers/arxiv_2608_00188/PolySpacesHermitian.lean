module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Ben Taher, K. Schmüdgen, E. H.
   Zerouali, "The Quaternionic Moment Problem", arXiv:2608.00188,
   https://arxiv.org/abs/2608.00188. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00188.QuatPrelims
public import Papers.arxiv_2608_00188.BasicPolySpace
public import Papers.arxiv_2608_00188.QuatChoquet
public import PaperLib.MeasureTheory.Integral.AdaptedChoquet
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Hermitian Parts and Adaptedness of Quaternionic Polynomial Spaces

Formalizes Sections 4.1 (part 2) through 4.4 of *The Quaternionic Moment Problem*
(`arXiv:2608.00188`, lines 871–1435): the real basic polynomial `∗`-algebra
`\mathbb{H}^0_{\mathbb{R}}[q^*, q]` (`\ref{eq24}`), hermitian part characterizations
(`\label{realpartH_L}`, `\ref{herpart}`, `\ref{herpart1}`), Remark `\ref{rem4.6}(2)`, the
intermediate polynomial spaces `\mathbb{H}^k[q^*, q]`, the repaired Theorem `\label{herhk}`, the
full polynomial
`∗`-algebra `\mathbb{H}^\infty[q^*, q]`, and the adapted-subspace property on closed subsets `K
⊆ ℍ`. Formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2608_00188.coordCMap`, `mvPolyToCMap`, `imagNormSqCMap`, `normSqCMap`,
  `symmPolySubalg`: coordinate embedding `ℝ[x₀, x₁, x₂, x₃] ↪ C(ℍ, ℝ)` and symmetric polynomial
  subalgebra `ℝ[x₀, x₁² + x₂² + x₃²]`.
- `Papers.arxiv_2608_00188.basicRealPolySubalg`, `hermitianPart_basicRealPolySubalg`,
  `hermitianPart_basicPolySpace`, `complex_polyAlgebra_decomp`, `complex_polySubmodule_eq_top`,
  `not_isTwoSidedHSubspace_basicRealPolySubalg`: `\mathbb{H}^0_{\mathbb{R}}[q^*, q]` (`\ref{eq24}`),
  Theorem `\label{realpartH_L}`, and Remark `\ref{rem4.6}(1)–(2)`.
- `Papers.arxiv_2608_00188.polyGen`, `polySpace`, `polySpace_succ_eq_span_mul`,
  `mem_polySpace_iff_herParts`, `hermitianPart_polySpace_succ`, `imagMonom`,
  `hermitianPart_polySpace`: intermediate spaces `\mathbb{H}^k[q^*, q]` (`\label{defihk}`,
  repaired `\label{herhk}`).
- `Papers.arxiv_2608_00188.fullPolySubalg`, `polySpaceWithTop`,
  `hermitianPart_fullPolySpace`, `mem_fullPolySpace_iff`, `isAdaptedSubspace_polySpaceWithTop`:
  `\mathbb{H}^\infty[q^*, q]` and
  adaptedness on closed `K ⊆ ℍ`.

## Formalization notes

Theorem `\label{herhk}` (lines 1294, 1301) prints `x_1^2 + x_2^2 + x_3^3` with exponent `3` on
`x_3` in place of `x_1^2 + x_2^2 + x_3^2`; the intended symmetric subalgebra
`symmPolySubalg` (`\mathbb{R}[x₀, x₁² + x₂² + x₃²]`) is formalized here.
-/

public noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators Quaternion

namespace Papers.arxiv_2608_00188

/-! ### 1. Multivariate polynomial embedding and `symmPolySubalg` -/

section PolyEmbedding

/-- Coordinate projection `x_i : C(ℍ, ℝ)` for `i : Fin 4` (`x₀, x₁, x₂, x₃`). -/
def coordCMap (i : Fin 4) : C(ℍ, ℝ) where
  toFun q := Quaternion.equivTuple ℝ q i
  continuous_toFun := by
    fin_cases i
    · exact Quaternion.continuous_re
    · exact Quaternion.continuous_imI
    · exact Quaternion.continuous_imJ
    · exact Quaternion.continuous_imK

lemma coordCMap_def (i : Fin 4) :
    coordCMap i = ⟨fun q ↦ Quaternion.equivTuple ℝ q i, by
      fin_cases i <;> first | exact Quaternion.continuous_re | exact Quaternion.continuous_imI |
        exact Quaternion.continuous_imJ | exact Quaternion.continuous_imK⟩ := by rfl

theorem coordCMap_apply (i : Fin 4) (q : ℍ) :
    coordCMap i q = Quaternion.equivTuple ℝ q i := by rfl

@[simp, grind =] theorem coordCMap_zero_apply (q : ℍ) : coordCMap 0 q = q.re := by rfl
@[simp, grind =] theorem coordCMap_one_apply (q : ℍ) : coordCMap 1 q = q.imI := by rfl
@[simp, grind =] theorem coordCMap_two_apply (q : ℍ) : coordCMap 2 q = q.imJ := by rfl
@[simp, grind =] theorem coordCMap_three_apply (q : ℍ) : coordCMap 3 q = q.imK := by rfl

/-- Coordinate formulas (`\ref{coordinates}`) lifted to `C(ℍ, ℍ)`. -/
theorem toQuatCMap_coordCMap_eq (q : ℍ) :
    toQuatCMap (coordCMap 0) q = (1 / 2 : ℝ) • (q + star q) ∧
      toQuatCMap (coordCMap 1) q = (1 / 2 : ℝ) • (star q * qI - qI * q) ∧
      toQuatCMap (coordCMap 2) q = (1 / 2 : ℝ) • (star q * qJ - qJ * q) ∧
      toQuatCMap (coordCMap 3) q = (1 / 2 : ℝ) • (star q * qK - qK * q) :=
  ⟨by simpa using re_coe_eq_add_star q, by simpa using imI_coe_eq_star_mul_sub q,
    by simpa using imJ_coe_eq_star_mul_sub q, by simpa using imK_coe_eq_star_mul_sub q⟩

/-- Real algebra embedding `ℝ[x₀, x₁, x₂, x₃] →ₐ[ℝ] C(ℍ, ℝ)`. -/
def mvPolyToCMap : MvPolynomial (Fin 4) ℝ →ₐ[ℝ] C(ℍ, ℝ) :=
  MvPolynomial.aeval coordCMap

lemma mvPolyToCMap_def : mvPolyToCMap = MvPolynomial.aeval coordCMap := by rfl

@[simp, grind =] theorem mvPolyToCMap_X (i : Fin 4) :
    mvPolyToCMap (MvPolynomial.X i) = coordCMap i := by
  rw [mvPolyToCMap_def, MvPolynomial.aeval_X]

theorem mvPolyToCMap_apply_symm (P : MvPolynomial (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    mvPolyToCMap P ((Quaternion.equivTuple ℝ).symm x) = MvPolynomial.eval x P := by
  rw [mvPolyToCMap_def]
  induction P using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ hp hq => simp only [map_add, ContinuousMap.add_apply]; rw [hp, hq]
  | mul_X _ _ hp =>
    simp only [map_mul, MvPolynomial.aeval_X, ContinuousMap.mul_apply, hp, coordCMap_apply,
      Equiv.apply_symm_apply, MvPolynomial.eval_X]

theorem mvPolyToCMap_injective : Function.Injective mvPolyToCMap := by
  intro P Q hPQ
  refine MvPolynomial.funext fun x ↦ ?_
  have hx := DFunLike.congr_fun hPQ ((Quaternion.equivTuple ℝ).symm x)
  rwa [mvPolyToCMap_apply_symm, mvPolyToCMap_apply_symm] at hx

/-- Pure-imaginary norm squared `x₁² + x₂² + x₃²` in `C(ℍ, ℝ)`. -/
def imagNormSqCMap : C(ℍ, ℝ) :=
  coordCMap 1 ^ 2 + coordCMap 2 ^ 2 + coordCMap 3 ^ 2

lemma imagNormSqCMap_def :
    imagNormSqCMap = coordCMap 1 ^ 2 + coordCMap 2 ^ 2 + coordCMap 3 ^ 2 := by rfl

@[simp, grind =] theorem imagNormSqCMap_apply (q : ℍ) :
    imagNormSqCMap q = q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by rfl

/-- Quaternion norm squared `‖q‖² = x₀² + x₁² + x₂² + x₃²` in `C(ℍ, ℝ)`. -/
def normSqCMap : C(ℍ, ℝ) := coordCMap 0 ^ 2 + imagNormSqCMap

lemma normSqCMap_def : normSqCMap = coordCMap 0 ^ 2 + imagNormSqCMap := by rfl

@[simp, grind =] theorem normSqCMap_apply (q : ℍ) :
    normSqCMap q = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  simp only [normSqCMap_def, imagNormSqCMap_def, ContinuousMap.add_apply, ContinuousMap.pow_apply,
    coordCMap_zero_apply, coordCMap_one_apply, coordCMap_two_apply, coordCMap_three_apply]
  ring

theorem normSqCMap_eq_norm_sq (q : ℍ) : normSqCMap q = ‖q‖ ^ 2 := by
  have h1 : Quaternion.normSq q = ‖q‖ ^ 2 := by rw [Quaternion.normSq_eq_norm_mul_self, sq]
  rw [← h1, Quaternion.normSq_def', normSqCMap_apply]

theorem toQuatCMap_normSqCMap_eq : toQuatCMap normSqCMap = basicMonomial 1 1 :=
  ContinuousMap.ext fun q ↦ by
    have h := (star_mul_self_eq_self_mul_star q).2
    simp only [toQuatCMap_apply, normSqCMap_eq_norm_sq, basicMonomial_apply, pow_one]
    exact h.symm

/-- The symmetric polynomial subalgebra `ℝ[x₀, x₁² + x₂² + x₃²]` inside `C(ℍ, ℝ)`. -/
def symmPolySubalg : Subalgebra ℝ C(ℍ, ℝ) :=
  Algebra.adjoin ℝ {coordCMap 0, imagNormSqCMap}

lemma symmPolySubalg_def : symmPolySubalg = Algebra.adjoin ℝ {coordCMap 0, imagNormSqCMap} := by
  rfl

theorem coordCMap_zero_mem_symmPolySubalg : coordCMap 0 ∈ symmPolySubalg :=
  Algebra.subset_adjoin (by simp)

theorem imagNormSqCMap_mem_symmPolySubalg : imagNormSqCMap ∈ symmPolySubalg :=
  Algebra.subset_adjoin (by simp)

theorem normSqCMap_mem_symmPolySubalg : normSqCMap ∈ symmPolySubalg := by
  rw [normSqCMap_def]
  exact symmPolySubalg.add_mem (symmPolySubalg.pow_mem coordCMap_zero_mem_symmPolySubalg 2)
    imagNormSqCMap_mem_symmPolySubalg

theorem mem_symmPolySubalg_iff {g : C(ℍ, ℝ)} :
    g ∈ symmPolySubalg ↔
      ∃ P : MvPolynomial (Fin 2) ℝ, g = MvPolynomial.aeval ![coordCMap 0, imagNormSqCMap] P := by
  have hrange : Set.range ![coordCMap 0, imagNormSqCMap] = {coordCMap 0, imagNormSqCMap} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [symmPolySubalg_def, ← hrange, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨fun ⟨P, hP⟩ ↦ ⟨P, hP.symm⟩, fun ⟨P, hP⟩ ↦ ⟨P, hP.symm⟩⟩

theorem symmPolySubalg_le_mvPolyToCMap_range : symmPolySubalg ≤ mvPolyToCMap.range := by
  rw [symmPolySubalg_def, Algebra.adjoin_le_iff]
  intro g hg
  rcases hg with rfl | rfl
  · exact ⟨MvPolynomial.X 0, mvPolyToCMap_X 0⟩
  · refine ⟨MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2, ?_⟩
    simp [imagNormSqCMap_def]

end PolyEmbedding

/-! ### 2. Real basic polynomial `∗`-algebra, Theorem `\label{realpartH_L}`,
Remark `\ref{rem4.6}` -/

section RealBasicPoly

private lemma basicReal_adjoin_comm :
    ∀ f ∈ Algebra.adjoin ℝ (Set.range (fun p : ℕ × ℕ ↦ basicMonomial p.1 p.2)),
    ∀ g ∈ Algebra.adjoin ℝ (Set.range (fun p : ℕ × ℕ ↦ basicMonomial p.1 p.2)),
      f * g = g * f := by
  have hgen : Set.Pairwise (Set.range (fun p : ℕ × ℕ ↦ basicMonomial p.1 p.2)) Commute := by
    rintro _ ⟨⟨k, l⟩, rfl⟩ _ ⟨⟨m, n⟩, rfl⟩ _
    exact basicMonomial_mul_comm k l m n
  have hcomm := Algebra.isMulCommutative_adjoin ℝ hgen
  intro f hf g hg
  exact congrArg Subtype.val (hcomm.1.1 ⟨f, hf⟩ ⟨g, hg⟩)

/-- The real basic quaternionic polynomial `∗`-subalgebra `\mathbb{H}^0_{\mathbb{R}}[q^*, q]`
(`\ref{eq24}`) inside `C(ℍ, ℍ)`. -/
def basicRealPolySubalg : QuatStarSubalgebra where
  toSubalgebra := Algebra.adjoin ℝ (Set.range (fun p : ℕ × ℕ ↦ basicMonomial p.1 p.2))
  star_mem' f hf := by
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨⟨k, l⟩, rfl⟩
      rw [star_basicMonomial]
      exact Algebra.subset_adjoin ⟨(l, k), rfl⟩
    | algebraMap r =>
      have heq : star (algebraMap ℝ C(ℍ, ℍ) r) = algebraMap ℝ C(ℍ, ℍ) r :=
        ContinuousMap.ext fun _ ↦ by simp [Algebra.algebraMap_eq_smul_one]
      rw [heq]
      exact Subalgebra.algebraMap_mem _ r
    | add x y _ _ ihx ihy =>
      rw [star_add]
      exact Subalgebra.add_mem _ ihx ihy
    | mul x y hx hy ihx ihy =>
      rw [star_mul, basicReal_adjoin_comm (star y) ihy (star x) ihx]
      exact Subalgebra.mul_mem _ ihx ihy

theorem basicRealPolySubalg_def :
    basicRealPolySubalg.toSubalgebra =
      Algebra.adjoin ℝ (Set.range (fun p : ℕ × ℕ ↦ basicMonomial p.1 p.2)) := by rfl

theorem basicMonomial_mem_basicRealPolySubalg (k l : ℕ) :
    basicMonomial k l ∈ basicRealPolySubalg.toSubalgebra :=
  Algebra.subset_adjoin ⟨(k, l), rfl⟩

theorem basicRealPolySubalg_comm (f g : basicRealPolySubalg.toSubalgebra) : f * g = g * f :=
  Subtype.ext (basicReal_adjoin_comm f.1 f.2 g.1 g.2)

theorem basicRealPolySubalg_toSubmodule_eq_span :
    basicRealPolySubalg.toSubalgebra.toSubmodule =
      Submodule.span ℝ (Set.range (fun p : ℕ × ℕ ↦ basicMonomial p.1 p.2)) := by
  let S := Submodule.span ℝ (Set.range (fun p : ℕ × ℕ ↦ basicMonomial p.1 p.2))
  have hmul : ∀ u ∈ S, ∀ v ∈ S, u * v ∈ S := by
    have hgen : ∀ k l : ℕ, ∀ v ∈ S, basicMonomial k l * v ∈ S := fun k l v hv ↦ by
      change v ∈ S.comap (LinearMap.mulLeft ℝ (basicMonomial k l))
      refine (Submodule.span_le.mpr ?_) hv
      rintro _ ⟨⟨m, n⟩, rfl⟩
      change basicMonomial k l * basicMonomial m n ∈ S
      rw [basicMonomial_mul_eq]
      exact Submodule.subset_span ⟨(k + m, l + n), rfl⟩
    intro u hu v hv
    change u ∈ S.comap (LinearMap.mulRight ℝ v)
    refine (Submodule.span_le.mpr ?_) hu
    rintro _ ⟨⟨k, l⟩, rfl⟩
    exact hgen k l v hv
  apply le_antisymm
  · rw [basicRealPolySubalg_def]
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem _ hx => exact Submodule.subset_span hx
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one, ← basicMonomial_zero_zero]
      exact Submodule.smul_mem S r (Submodule.subset_span ⟨(0, 0), rfl⟩)
    | add _ _ _ _ ihx ihy => exact Submodule.add_mem S ihx ihy
    | mul _ _ _ _ ihx ihy => exact hmul _ ihx _ ihy
  · rw [Submodule.span_le]
    exact fun _ hx ↦ Algebra.subset_adjoin hx

theorem basicRealPolySubalg_le_basicPolySpace :
    basicRealPolySubalg.toSubalgebra.toSubmodule ≤ basicPolySpace := by
  rw [basicRealPolySubalg_toSubmodule_eq_span, Submodule.span_le]
  intro x hx
  rcases hx with ⟨⟨k, l⟩, rfl⟩
  exact basicMonomial_mem_basicPolySpace k l

/-- Pure imaginary part `x_I = i x_1 + j x_2 + k x_3` in `C(ℍ, ℍ)`. -/
private def imagQuatCMap : C(ℍ, ℍ) :=
  ContinuousMap.const ℍ qI * toQuatCMap (coordCMap 1) +
    ContinuousMap.const ℍ qJ * toQuatCMap (coordCMap 2) +
    ContinuousMap.const ℍ qK * toQuatCMap (coordCMap 3)

@[simp] private lemma imagQuatCMap_apply (q : ℍ) : imagQuatCMap q = q.im := by
  ext <;> simp [imagQuatCMap, qI_def, qJ_def, qK_def]

private lemma basicMonomial_zero_one_eq :
    basicMonomial 0 1 = toQuatCMap (coordCMap 0) + imagQuatCMap :=
  ContinuousMap.ext fun q ↦ by
    simp only [basicMonomial_apply, pow_zero, pow_one, one_mul, ContinuousMap.add_apply,
      toQuatCMap_apply, coordCMap_zero_apply, imagQuatCMap_apply]
    exact (Quaternion.re_add_im q).symm

private lemma basicMonomial_one_zero_eq :
    basicMonomial 1 0 = toQuatCMap (coordCMap 0) - imagQuatCMap :=
  ContinuousMap.ext fun q ↦ by
    simp only [basicMonomial_apply, pow_one, pow_zero, mul_one, ContinuousMap.sub_apply,
      toQuatCMap_apply, coordCMap_zero_apply, imagQuatCMap_apply]
    ext <;> simp

private lemma imagQuatCMap_sq : imagQuatCMap ^ 2 = -toQuatCMap imagNormSqCMap :=
  ContinuousMap.ext fun q ↦ by
    rw [sq, ContinuousMap.mul_apply, imagQuatCMap_apply, ContinuousMap.neg_apply,
      toQuatCMap_apply, imagNormSqCMap_apply]
    ext <;> simp [sq] <;> ring

private lemma imag_mul_imag (q : ℍ) : q.im * q.im = (-(imagNormSqCMap q) : ℍ) := by
  have h := DFunLike.congr_fun imagQuatCMap_sq q
  simpa [sq, imagQuatCMap_apply, toQuatCMap_apply] using h

private lemma basicMonomial_eq_decomp (k n : ℕ) :
    ∃ f₀ ∈ symmPolySubalg, ∃ f₁ ∈ symmPolySubalg,
      basicMonomial k n = toQuatCMap f₀ + toQuatCMap f₁ * imagQuatCMap := by
  induction k generalizing n with
  | zero =>
    induction n with
    | zero => exact ⟨1, symmPolySubalg.one_mem, 0, symmPolySubalg.zero_mem, by ext q <;> simp⟩
    | succ n ih =>
      obtain ⟨f₀, hf₀, f₁, hf₁, heq⟩ := ih
      refine ⟨f₀ * coordCMap 0 - f₁ * imagNormSqCMap,
        symmPolySubalg.sub_mem (symmPolySubalg.mul_mem hf₀ coordCMap_zero_mem_symmPolySubalg)
          (symmPolySubalg.mul_mem hf₁ imagNormSqCMap_mem_symmPolySubalg),
        f₀ + f₁ * coordCMap 0,
        symmPolySubalg.add_mem hf₀ (symmPolySubalg.mul_mem hf₁ coordCMap_zero_mem_symmPolySubalg),
        ContinuousMap.ext fun q ↦ ?_⟩
      have hq : basicMonomial 0 (n + 1) q =
          (toQuatCMap f₀ + toQuatCMap f₁ * imagQuatCMap) q * basicMonomial 0 1 q :=
        DFunLike.congr_fun
          ((basicMonomial_mul_eq 0 n 0 1).symm.trans (congrArg (· * basicMonomial 0 1) heq)) q
      have hcomm : q.im * (q.re : ℍ) = (q.re : ℍ) * q.im := (Algebra.commutes q.re q.im).symm
      simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, toQuatCMap_apply,
        imagQuatCMap_apply, coordCMap_zero_apply, ContinuousMap.sub_apply] at hq ⊢
      rw [hq, basicMonomial_zero_one_eq, ContinuousMap.add_apply, toQuatCMap_apply,
        imagQuatCMap_apply, coordCMap_zero_apply, add_mul, mul_add, mul_add,
        mul_assoc (f₁ q : ℍ) q.im (q.re : ℍ), hcomm, ← mul_assoc (f₁ q : ℍ) (q.re : ℍ) q.im,
        mul_assoc (f₁ q : ℍ) q.im q.im, imag_mul_imag q, mul_neg, ← Quaternion.coe_mul,
        ← Quaternion.coe_mul]
      simp only [Quaternion.coe_sub, Quaternion.coe_mul, Quaternion.coe_add, add_mul]; abel
  | succ k ih =>
    obtain ⟨f₀, hf₀, f₁, hf₁, heq⟩ := ih n
    refine ⟨f₀ * coordCMap 0 + f₁ * imagNormSqCMap,
      symmPolySubalg.add_mem (symmPolySubalg.mul_mem hf₀ coordCMap_zero_mem_symmPolySubalg)
        (symmPolySubalg.mul_mem hf₁ imagNormSqCMap_mem_symmPolySubalg),
      f₁ * coordCMap 0 - f₀,
      symmPolySubalg.sub_mem (symmPolySubalg.mul_mem hf₁ coordCMap_zero_mem_symmPolySubalg) hf₀,
      ContinuousMap.ext fun q ↦ ?_⟩
    have hq : basicMonomial (k + 1) n q =
        (toQuatCMap f₀ + toQuatCMap f₁ * imagQuatCMap) q * basicMonomial 1 0 q :=
      DFunLike.congr_fun (by
        have h1 : basicMonomial (k + 1) n = basicMonomial k n * basicMonomial 1 0 := by
          rw [basicMonomial_mul_eq, add_zero]
        exact h1.trans (congrArg (· * basicMonomial 1 0) heq)) q
    have hcomm : q.im * (q.re : ℍ) = (q.re : ℍ) * q.im := (Algebra.commutes q.re q.im).symm
    simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.sub_apply,
      toQuatCMap_apply, imagQuatCMap_apply, coordCMap_zero_apply] at hq ⊢
    rw [hq, basicMonomial_one_zero_eq, ContinuousMap.sub_apply, toQuatCMap_apply,
      imagQuatCMap_apply, coordCMap_zero_apply, add_mul, mul_sub, mul_sub,
      mul_assoc (f₁ q : ℍ) q.im (q.re : ℍ), hcomm, ← mul_assoc (f₁ q : ℍ) (q.re : ℍ) q.im,
      mul_assoc (f₁ q : ℍ) q.im q.im, imag_mul_imag q, mul_neg, sub_neg_eq_add,
      ← Quaternion.coe_mul, ← Quaternion.coe_mul]
    simp only [Quaternion.coe_add, Quaternion.coe_sub, Quaternion.coe_mul, sub_mul]; abel

private lemma reCoordCMap_basicMonomial_mem (k n : ℕ) :
    reCoordCMap (basicMonomial k n) ∈ symmPolySubalg := by
  obtain ⟨f₀, hf₀, f₁, _, heq⟩ := basicMonomial_eq_decomp k n
  have hre : reCoordCMap (basicMonomial k n) = f₀ := ContinuousMap.ext fun q ↦ by
    have hq := DFunLike.congr_fun heq q
    simp only [reCoordCMap_apply, hq, ContinuousMap.add_apply, ContinuousMap.mul_apply,
      toQuatCMap_apply, imagQuatCMap_apply, Quaternion.re_add, Quaternion.re_coe,
      Quaternion.coe_mul_eq_smul, Quaternion.re_smul, Quaternion.re_im]
    ring
  rwa [hre]

private lemma toQuatCMap_coordCMap_zero_mem_basicReal :
    toQuatCMap (coordCMap 0) ∈ basicRealPolySubalg.toSubalgebra := by
  rw [show toQuatCMap (coordCMap 0) = (1 / 2 : ℝ) • (basicMonomial 0 1 + basicMonomial 1 0) from
    ContinuousMap.ext fun q ↦ by
      simp only [toQuatCMap_apply, coordCMap_zero_apply, ContinuousMap.smul_apply,
        ContinuousMap.add_apply, basicMonomial_apply, pow_zero, pow_one, one_mul, mul_one]
      rw [re_coe_eq_add_star q, add_comm]]
  exact Subalgebra.smul_mem _ (Subalgebra.add_mem _ (basicMonomial_mem_basicRealPolySubalg 0 1)
    (basicMonomial_mem_basicRealPolySubalg 1 0)) _

private lemma toQuatCMap_imagNormSqCMap_mem_basicReal :
    toQuatCMap imagNormSqCMap ∈ basicRealPolySubalg.toSubalgebra := by
  rw [show toQuatCMap imagNormSqCMap = basicMonomial 1 1 - toQuatCMap (coordCMap 0) ^ 2 by
    rw [← toQuatCMap_normSqCMap_eq, ← map_pow, ← map_sub]; congr 1
    rw [normSqCMap_def, add_sub_cancel_left]]
  exact Subalgebra.sub_mem _ (basicMonomial_mem_basicRealPolySubalg 1 1)
    (Subalgebra.pow_mem _ toQuatCMap_coordCMap_zero_mem_basicReal 2)

private lemma symmPolySubalg_toQuatCMap_mem_basicReal {g : C(ℍ, ℝ)} (hg : g ∈ symmPolySubalg) :
    toQuatCMap g ∈ basicRealPolySubalg.toSubalgebra := by
  rw [symmPolySubalg_def] at hg
  induction hg using Algebra.adjoin_induction with
  | mem _ hx =>
    rcases hx with rfl | rfl
    · exact toQuatCMap_coordCMap_zero_mem_basicReal
    · exact toQuatCMap_imagNormSqCMap_mem_basicReal
  | algebraMap r => rw [toQuatCMap.commutes r]; exact Subalgebra.algebraMap_mem _ r
  | add _ _ _ _ ihx ihy => rw [map_add]; exact Subalgebra.add_mem _ ihx ihy
  | mul _ _ _ _ ihx ihy => rw [map_mul]; exact Subalgebra.mul_mem _ ihx ihy

/-- Equation `\ref{herpart}` in Theorem `\label{realpartH_L}`:
`\mathbb{H}^0_{\mathbb{R}}[q^*, q]_{\mathrm{her}} = \mathbb{R}[x₀, x₁² + x₂² + x₃²]`. -/
theorem hermitianPart_basicRealPolySubalg :
    hermitianPart basicRealPolySubalg.toSubalgebra.toSubmodule = symmPolySubalg.toSubmodule := by
  apply le_antisymm
  · intro g hg
    have hg_img : g ∈ (hermitianPart basicRealPolySubalg.toSubalgebra.toSubmodule : Set C(ℍ, ℝ)) :=
      hg
    rw [hermitianPart_eq_image_reCoord basicRealPolySubalg.isStarInvariant] at hg_img
    rcases hg_img with ⟨f, hf, rfl⟩
    change f ∈ basicRealPolySubalg.toSubalgebra.toSubmodule at hf
    rw [basicRealPolySubalg_toSubmodule_eq_span] at hf
    change f ∈ symmPolySubalg.toSubmodule.comap reCoordCMap
    refine (Submodule.span_le.mpr ?_) hf
    rintro _ ⟨⟨k, l⟩, rfl⟩
    exact reCoordCMap_basicMonomial_mem k l
  · intro g hg; rw [mem_hermitianPart_iff]; exact symmPolySubalg_toQuatCMap_mem_basicReal hg

theorem hermitianSubalgebra_basicRealPolySubalg :
    hermitianSubalgebra basicRealPolySubalg = symmPolySubalg := by
  ext g
  rw [← Subalgebra.mem_toSubmodule, hermitianSubalgebra_toSubmodule,
    hermitianPart_basicRealPolySubalg, Subalgebra.mem_toSubmodule]

private lemma re_const_mul_coe_mul_const (τ σ : ℍ) (r : ℝ) :
    (τ * (r : ℍ) * σ).re = (τ * σ).re * r := by
  rw [mul_assoc, show (r : ℍ) * σ = σ * (r : ℍ) from Algebra.commutes r σ,
    ← mul_assoc, show (τ * σ) * (r : ℍ) = r • (τ * σ) from by
      rw [Algebra.smul_def, Algebra.commutes r (τ * σ)]; rfl,
    Quaternion.re_smul, smul_eq_mul, mul_comm]

private lemma re_const_mul_coe_mul_unit_mul_const (τ u σ : ℍ) (a b : ℝ) :
    (τ * ((a : ℍ) * ((b : ℍ) * u)) * σ).re = (τ * u * σ).re * (b * a) := by
  have h1 : τ * ((a : ℍ) * ((b : ℍ) * u)) * σ = (a * b) • (τ * u * σ) := by
    rw [← mul_assoc (a : ℍ), ← Quaternion.coe_mul, ← mul_assoc τ ((a * b : ℝ) : ℍ) u,
      show τ * ((a * b : ℝ) : ℍ) = ((a * b : ℝ) : ℍ) * τ from (Algebra.commutes (a * b) τ).symm,
      mul_assoc ((a * b : ℝ) : ℍ) τ u, mul_assoc ((a * b : ℝ) : ℍ) (τ * u) σ,
      Algebra.smul_def]
    rfl
  rw [h1, Quaternion.re_smul, smul_eq_mul, mul_comm b a, mul_comm (a * b)]

private lemma reCoordCMap_const_mul_basicMonomial_mul_const_mem (τ σ : ℍ) (k n : ℕ) :
    reCoordCMap (ContinuousMap.const ℍ τ * basicMonomial k n * ContinuousMap.const ℍ σ) ∈
      symmPolySubalg.toSubmodule ⊔
        (symmPolySubalg.toSubmodule.map (LinearMap.mulLeft ℝ (coordCMap 1))) ⊔
        (symmPolySubalg.toSubmodule.map (LinearMap.mulLeft ℝ (coordCMap 2))) ⊔
        (symmPolySubalg.toSubmodule.map (LinearMap.mulLeft ℝ (coordCMap 3))) := by
  obtain ⟨f₀, hf₀, f₁, hf₁, heq⟩ := basicMonomial_eq_decomp k n
  let R := symmPolySubalg.toSubmodule ⊔
    (symmPolySubalg.toSubmodule.map (LinearMap.mulLeft ℝ (coordCMap 1))) ⊔
    (symmPolySubalg.toSubmodule.map (LinearMap.mulLeft ℝ (coordCMap 2))) ⊔
    (symmPolySubalg.toSubmodule.map (LinearMap.mulLeft ℝ (coordCMap 3)))
  have hsplit :
      reCoordCMap (ContinuousMap.const ℍ τ * basicMonomial k n * ContinuousMap.const ℍ σ) =
      (τ * σ).re • f₀ + (τ * qI * σ).re • (coordCMap 1 * f₁) +
        (τ * qJ * σ).re • (coordCMap 2 * f₁) + (τ * qK * σ).re • (coordCMap 3 * f₁) := by
    refine ContinuousMap.ext fun q ↦ ?_
    have hq := DFunLike.congr_fun heq q
    have him : q.im = (q.imI : ℍ) * qI + (q.imJ : ℍ) * qJ + (q.imK : ℍ) * qK := by
      ext <;> simp [qI_def, qJ_def, qK_def]
    simp only [reCoordCMap_apply, ContinuousMap.mul_apply, ContinuousMap.const_apply, hq,
      ContinuousMap.add_apply, toQuatCMap_apply, imagQuatCMap_apply]
    rw [him]
    simp only [mul_add, add_mul, Quaternion.re_add, re_const_mul_coe_mul_const,
      re_const_mul_coe_mul_unit_mul_const, ContinuousMap.smul_apply, ContinuousMap.mul_apply,
      coordCMap_one_apply, coordCMap_two_apply, coordCMap_three_apply, smul_eq_mul]
    ring
  rw [hsplit]
  exact R.add_mem (R.add_mem (R.add_mem
    (R.smul_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left hf₀))))
    (R.smul_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_sup_right (Submodule.mem_map_of_mem hf₁))))))
    (R.smul_mem _ (Submodule.mem_sup_left
      (Submodule.mem_sup_right (Submodule.mem_map_of_mem hf₁)))))
    (R.smul_mem _ (Submodule.mem_sup_right (Submodule.mem_map_of_mem hf₁)))

private lemma coord_mul_symmPoly_mem_hermitianPart_basicPolySpace (u : ℍ) {c : C(ℍ, ℝ)}
    (hc : toQuatCMap c =
      (1 / 2 : ℝ) • (basicMonomial 1 0 * ContinuousMap.const ℍ u -
        ContinuousMap.const ℍ u * basicMonomial 0 1))
    {f : C(ℍ, ℝ)} (hf : f ∈ symmPolySubalg) :
    c * f ∈ hermitianPart basicPolySpace := by
  have hprod : toQuatCMap (c * f) =
      (1 / 2 : ℝ) • (basicMonomial 1 0 * toQuatCMap f * ContinuousMap.const ℍ u -
        ContinuousMap.const ℍ u * (basicMonomial 0 1 * toQuatCMap f)) :=
    ContinuousMap.ext fun q ↦ by
      have hq := DFunLike.congr_fun hc q
      have hc1 : u * (f q : ℍ) = (f q : ℍ) * u := by
        simpa [Algebra.algebraMap_eq_smul_one] using (Algebra.commutes (f q) u).symm
      have hc2 : q * (f q : ℍ) = (f q : ℍ) * q := by
        simpa [Algebra.algebraMap_eq_smul_one] using (Algebra.commutes (f q) q).symm
      simp only [map_mul, ContinuousMap.mul_apply, ContinuousMap.smul_apply,
        ContinuousMap.sub_apply, ContinuousMap.const_apply, toQuatCMap_apply] at hq ⊢
      rw [hq, smul_mul_assoc, sub_mul, mul_assoc ((basicMonomial 1 0) q) u (f q : ℍ), hc1,
        ← mul_assoc ((basicMonomial 1 0) q) (f q : ℍ) u,
        mul_assoc u ((basicMonomial 0 1) q) (f q : ℍ),
        show (basicMonomial 0 1) q * (f q : ℍ) = (f q : ℍ) * (basicMonomial 0 1) q by
          simp [basicMonomial_apply, hc2]]
  rw [mem_hermitianPart_iff, hprod]
  have hf_real := symmPolySubalg_toQuatCMap_mem_basicReal hf
  exact basicPolySpace.smul_mem _ (basicPolySpace.sub_mem
    (isTwoSidedHSubspace_basicPolySpace.mul_const_mem (basicRealPolySubalg_le_basicPolySpace
      (Subalgebra.mul_mem _ (basicMonomial_mem_basicRealPolySubalg 1 0) hf_real)) u)
    (isTwoSidedHSubspace_basicPolySpace.const_mul_mem u (basicRealPolySubalg_le_basicPolySpace
      (Subalgebra.mul_mem _ (basicMonomial_mem_basicRealPolySubalg 0 1) hf_real))))

/-- Equation `\ref{herpart1}` in Theorem `\label{realpartH_L}`:
`\mathbb{H}^0[q^*, q]_{\mathrm{her}} = R + x_1 R + x_2 R + x_3 R` where `R = symmPolySubalg`. -/
theorem hermitianPart_basicPolySpace :
    hermitianPart basicPolySpace =
      symmPolySubalg.toSubmodule ⊔
        (symmPolySubalg.toSubmodule.map (LinearMap.mulLeft ℝ (coordCMap 1))) ⊔
        (symmPolySubalg.toSubmodule.map (LinearMap.mulLeft ℝ (coordCMap 2))) ⊔
        (symmPolySubalg.toSubmodule.map (LinearMap.mulLeft ℝ (coordCMap 3))) := by
  let R := symmPolySubalg.toSubmodule ⊔
    (symmPolySubalg.toSubmodule.map (LinearMap.mulLeft ℝ (coordCMap 1))) ⊔
    (symmPolySubalg.toSubmodule.map (LinearMap.mulLeft ℝ (coordCMap 2))) ⊔
    (symmPolySubalg.toSubmodule.map (LinearMap.mulLeft ℝ (coordCMap 3)))
  change hermitianPart basicPolySpace = R
  apply le_antisymm
  · intro g hg
    have hg_img : g ∈ (hermitianPart basicPolySpace : Set C(ℍ, ℝ)) := hg
    rw [hermitianPart_eq_image_reCoord isStarInvariant_basicPolySpace] at hg_img
    rcases hg_img with ⟨f, hf, rfl⟩
    rw [basicPolySpace_def, twoSidedHSpan_def] at hf
    change f ∈ R.comap reCoordCMap
    refine (Submodule.span_le.mpr ?_) hf
    rintro _ ⟨τ, σ, _, ⟨⟨k, n⟩, rfl⟩, rfl⟩
    exact reCoordCMap_const_mul_basicMonomial_mul_const_mem τ σ k n
  · refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
    · exact fun g hg ↦ hermitianPart_mono basicRealPolySubalg_le_basicPolySpace
        (hermitianPart_basicRealPolySubalg ▸ hg)
    · rintro _ ⟨f, hf, rfl⟩
      exact coord_mul_symmPoly_mem_hermitianPart_basicPolySpace qI
        (ContinuousMap.ext fun q ↦ by simp [toQuatCMap_apply, imI_coe_eq_star_mul_sub q]) hf
    · rintro _ ⟨f, hf, rfl⟩
      exact coord_mul_symmPoly_mem_hermitianPart_basicPolySpace qJ
        (ContinuousMap.ext fun q ↦ by simp [toQuatCMap_apply, imJ_coe_eq_star_mul_sub q]) hf
    · rintro _ ⟨f, hf, rfl⟩
      exact coord_mul_symmPoly_mem_hermitianPart_basicPolySpace qK
        (ContinuousMap.ext fun q ↦ by simp [toQuatCMap_apply, imK_coe_eq_star_mul_sub q]) hf

theorem mem_hermitianPart_basicPolySpace_iff {g : C(ℍ, ℝ)} :
    g ∈ hermitianPart basicPolySpace ↔
      ∃ f₀ ∈ symmPolySubalg, ∃ f₁ ∈ symmPolySubalg, ∃ f₂ ∈ symmPolySubalg,
        ∃ f₃ ∈ symmPolySubalg,
          g = f₀ + coordCMap 1 * f₁ + coordCMap 2 * f₂ + coordCMap 3 * f₃ := by
  rw [hermitianPart_basicPolySpace]
  constructor
  · intro hg
    rcases Submodule.mem_sup.mp hg with ⟨a, ha, b, hb, rfl⟩
    rcases Submodule.mem_sup.mp ha with ⟨c, hc, d, hd, rfl⟩
    rcases Submodule.mem_sup.mp hc with ⟨f₀, hf₀, e, he, rfl⟩
    rcases Submodule.mem_map.mp he with ⟨f₁, hf₁, rfl⟩
    rcases Submodule.mem_map.mp hd with ⟨f₂, hf₂, rfl⟩
    rcases Submodule.mem_map.mp hb with ⟨f₃, hf₃, rfl⟩
    exact ⟨f₀, hf₀, f₁, hf₁, f₂, hf₂, f₃, hf₃, rfl⟩
  · rintro ⟨f₀, hf₀, f₁, hf₁, f₂, hf₂, f₃, hf₃, rfl⟩
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left hf₀)))
      (Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.mem_sup_right (Submodule.mem_map_of_mem hf₁)))))
      (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_map_of_mem hf₂))))
      (Submodule.mem_sup_right (Submodule.mem_map_of_mem hf₃))

/-- Remark `\ref{rem4.6}(2)`: `\mathbb{H}^0_{\mathbb{R}}[q^*, q]` is not a two-sided
`ℍ`-linear subspace of `C(ℍ, ℍ)`. -/
theorem not_isTwoSidedHSubspace_basicRealPolySubalg :
    ¬ IsTwoSidedHSubspace basicRealPolySubalg.toSubalgebra.toSubmodule := by
  intro htwo
  have hqI := htwo.const_mul_mem qI basicRealPolySubalg.toSubalgebra.one_mem
  have hreal : ∀ f ∈ basicRealPolySubalg.toSubalgebra.toSubmodule, IsRealQuat (f (1 : ℍ)) := by
    intro f hf
    change f ∈ basicRealPolySubalg.toSubalgebra at hf
    rw [basicRealPolySubalg_def] at hf
    induction hf using Algebra.adjoin_induction with
    | mem _ hx => rcases hx with ⟨⟨k, l⟩, rfl⟩; simp [isRealQuat_iff]
    | algebraMap _ => simp [Algebra.algebraMap_eq_smul_one, isRealQuat_iff]
    | add _ _ _ _ ihx ihy => exact ihx.add ihy
    | mul _ _ _ _ ihx ihy =>
      rw [ContinuousMap.mul_apply, isRealQuat_iff_eq_coe.mp ihx, isRealQuat_iff_eq_coe.mp ihy,
        ← Quaternion.coe_mul]
      exact isRealQuat_coe _
  have him := hreal _ hqI
  rw [ContinuousMap.mul_apply, ContinuousMap.const_apply, ContinuousMap.one_apply, mul_one,
    isRealQuat_iff] at him
  have h10 : (qI.im).imI = 1 := by simp [qI_def]
  rw [him] at h10
  norm_num at h10

/-- Remark `\ref{rem4.6}(1)`: in the complex case `z = x₀ + i x₁`,
`\mathbb{R}[x_0, x_1^2] + x_1 \mathbb{R}[x_0, x_1^2] = \mathbb{R}[x_0, x_1]`. -/
theorem complex_polyAlgebra_decomp (P : MvPolynomial (Fin 2) ℝ) :
    ∃ Q₀ Q₁ : MvPolynomial (Fin 2) ℝ,
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1 ^ 2] Q₀ +
        MvPolynomial.X 1 * MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1 ^ 2] Q₁ = P := by
  let φ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1 ^ 2]
  change ∃ Q₀ Q₁, φ Q₀ + MvPolynomial.X 1 * φ Q₁ = P
  induction P using MvPolynomial.induction_on with
  | C r => exact ⟨MvPolynomial.C r, 0, by simp⟩
  | add p q ihp ihq =>
    rcases ihp with ⟨p₀, p₁, hp⟩; rcases ihq with ⟨q₀, q₁, hq⟩
    exact ⟨p₀ + q₀, p₁ + q₁, by rw [map_add, map_add, mul_add, ← hp, ← hq]; ring⟩
  | mul_X p i ihp =>
    rcases ihp with ⟨Q₀, Q₁, hp⟩; rcases i with ⟨_ | _ | _, hi⟩
    · refine ⟨MvPolynomial.X 0 * Q₀, MvPolynomial.X 0 * Q₁, ?_⟩
      change φ (MvPolynomial.X 0 * Q₀) + MvPolynomial.X 1 * φ (MvPolynomial.X 0 * Q₁) =
        p * MvPolynomial.X 0
      rw [map_mul, map_mul, show φ (MvPolynomial.X 0) = MvPolynomial.X 0 by simp [φ], ← hp]; ring
    · refine ⟨MvPolynomial.X 1 * Q₁, Q₀, ?_⟩
      change φ (MvPolynomial.X 1 * Q₁) + MvPolynomial.X 1 * φ Q₀ = p * MvPolynomial.X 1
      rw [map_mul, show φ (MvPolynomial.X 1) = MvPolynomial.X 1 ^ 2 by simp [φ], ← hp]; ring
    · omega

theorem complex_polySubmodule_eq_top :
    let R : Subalgebra ℝ (MvPolynomial (Fin 2) ℝ) :=
      Algebra.adjoin ℝ {MvPolynomial.X 0, MvPolynomial.X 1 ^ 2}
    R.toSubmodule ⊔ R.toSubmodule.map (LinearMap.mulLeft ℝ (MvPolynomial.X 1)) = ⊤ := by
  intro R; rw [eq_top_iff]; intro P _
  let v : Fin 2 → MvPolynomial (Fin 2) ℝ := ![MvPolynomial.X 0, MvPolynomial.X 1 ^ 2]
  have hrange : (MvPolynomial.aeval v).range = R := by
    have hset : Set.range v = {MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1 ^ 2} := by
      ext x; simp only [Set.mem_range, Fin.exists_fin_two, v, Matrix.cons_val_zero,
        Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [← Algebra.adjoin_range_eq_range_aeval, hset]
  obtain ⟨Q₀, Q₁, hP⟩ := complex_polyAlgebra_decomp P
  rw [← hP]; exact Submodule.add_mem _ (Submodule.mem_sup_left (hrange ▸ ⟨Q₀, rfl⟩))
    (Submodule.mem_sup_right (Submodule.mem_map_of_mem (hrange ▸ ⟨Q₁, rfl⟩)))

end RealBasicPoly

/-! ### 3. Intermediate spaces `\mathbb{H}^k[q^*, q]` (`\label{defihk}`–`\label{herhk}`) -/

section IntermediatePolySpaces

/-- Inductive generator set for `\mathbb{H}^k[q^*, q]`:
`polyGen 0` is `{(q^*)^m q^n}`, and `polyGen (k + 1)` appends `* σ * (q^*)^m q^n`. -/
def polyGen : ℕ → Set C(ℍ, ℍ)
  | 0 => Set.range (fun p : ℕ × ℕ ↦ basicMonomial p.1 p.2)
  | k + 1 => { h | ∃ g ∈ polyGen k, ∃ (s : Fin 4) (m n : ℕ),
      h = g * ContinuousMap.const ℍ (sigUnit s) * basicMonomial m n }

lemma polyGen_zero : polyGen 0 = Set.range (fun p : ℕ × ℕ ↦ basicMonomial p.1 p.2) := by rfl

lemma polyGen_succ (k : ℕ) :
    polyGen (k + 1) = { h | ∃ g ∈ polyGen k, ∃ (s : Fin 4) (m n : ℕ),
      h = g * ContinuousMap.const ℍ (sigUnit s) * basicMonomial m n } := by rfl

theorem polyGen_subset_succ (k : ℕ) : polyGen k ⊆ polyGen (k + 1) := fun g hg ↦
  ⟨g, hg, 0, 0, 0, by simp⟩

/-- The intermediate quaternionic polynomial space `\mathbb{H}^k[q^*, q]`
for `k : ℕ`, defined as the two-sided `ℍ`-linear span of `polyGen k`. -/
def polySpace (k : ℕ) : Submodule ℝ C(ℍ, ℍ) := twoSidedHSpan (polyGen k)

lemma polySpace_def (k : ℕ) : polySpace k = twoSidedHSpan (polyGen k) := by rfl

theorem polySpace_zero : polySpace 0 = basicPolySpace := by
  rw [polySpace_def, polyGen_zero, basicPolySpace_def]

theorem one_mem_polySpace (k : ℕ) : (1 : C(ℍ, ℍ)) ∈ polySpace k := by
  have hsub : polyGen 0 ⊆ polyGen k := by
    induction k with
    | zero => exact Subset.rfl
    | succ _ ihn => exact ihn.trans (polyGen_subset_succ _)
  exact subset_twoSidedHSpan _ (hsub ⟨(0, 0), basicMonomial_zero_zero⟩)

theorem isTwoSidedHSubspace_polySpace (k : ℕ) : IsTwoSidedHSubspace (polySpace k) :=
  isTwoSidedHSubspace_twoSidedHSpan (polyGen k)

theorem polySpace_le_succ (k : ℕ) : polySpace k ≤ polySpace (k + 1) := by
  rw [polySpace_def, twoSidedHSpan_le_iff (isTwoSidedHSubspace_polySpace (k + 1))]
  exact (polyGen_subset_succ k).trans (subset_twoSidedHSpan (polyGen (k + 1)))

/-- Monotonicity `\mathbb{H}^k[q^*, q] \subseteq \mathbb{H}^l[q^*, q]` for `k ≤ l`
(`\ref{hkinclusion}`). -/
theorem polySpace_mono {k l : ℕ} (hkl : k ≤ l) : polySpace k ≤ polySpace l := by
  induction hkl with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (polySpace_le_succ _)

private lemma sigUnit_coeff_repr (c : ℍ) :
    c = c.re • sigUnit 0 + c.imI • sigUnit 1 + c.imJ • sigUnit 2 + c.imK • sigUnit 3 := by
  simpa [sigUnit_zero, sigUnit_one, sigUnit_two, sigUnit_three, Algebra.smul_def] using
    quaternion_eq_sum_units c

private lemma const_eq_sum_sigUnit (c : ℍ) :
    ContinuousMap.const ℍ c =
      c.re • ContinuousMap.const ℍ (sigUnit 0) + c.imI • ContinuousMap.const ℍ (sigUnit 1) +
        c.imJ • ContinuousMap.const ℍ (sigUnit 2) + c.imK • ContinuousMap.const ℍ (sigUnit 3) :=
  ContinuousMap.ext fun _ ↦ sigUnit_coeff_repr c

private lemma add_mem_polySpace4 (k : ℕ) {a b c d : C(ℍ, ℍ)} (r₀ r₁ r₂ r₃ : ℝ)
    (ha : a ∈ polySpace k) (hb : b ∈ polySpace k)
    (hc : c ∈ polySpace k) (hd : d ∈ polySpace k) :
    r₀ • a + r₁ • b + r₂ • c + r₃ • d ∈ polySpace k :=
  (polySpace k).add_mem ((polySpace k).add_mem ((polySpace k).add_mem
    ((polySpace k).smul_mem _ ha) ((polySpace k).smul_mem _ hb))
    ((polySpace k).smul_mem _ hc)) ((polySpace k).smul_mem _ hd)

private lemma polySpace_mul_const_mul_basicMonomial (k : ℕ) {f : C(ℍ, ℍ)} (hf : f ∈ polySpace k)
    (c : ℍ) (m n : ℕ) :
    f * ContinuousMap.const ℍ c * basicMonomial m n ∈ polySpace (k + 1) := by
  have hunit (s : Fin 4) : f * ContinuousMap.const ℍ (sigUnit s) * basicMonomial m n ∈
      polySpace (k + 1) := by
    rw [polySpace_def, twoSidedHSpan_def] at hf
    change f ∈ (polySpace (k + 1)).comap
      ((LinearMap.mulRight ℝ (basicMonomial m n)).comp
        (LinearMap.mulRight ℝ (ContinuousMap.const ℍ (sigUnit s))))
    refine (Submodule.span_le.mpr ?_) hf
    rintro _ ⟨a, b, g, hg, rfl⟩
    change ContinuousMap.const ℍ a * g * ContinuousMap.const ℍ b *
        ContinuousMap.const ℍ (sigUnit s) * basicMonomial m n ∈ polySpace (k + 1)
    rw [show ContinuousMap.const ℍ a * g * ContinuousMap.const ℍ b *
        ContinuousMap.const ℍ (sigUnit s) * basicMonomial m n =
        ContinuousMap.const ℍ a * (g * ContinuousMap.const ℍ (b * sigUnit s) *
          basicMonomial m n) from ContinuousMap.ext fun _ ↦ by simp [mul_assoc],
      const_eq_sum_sigUnit (b * sigUnit s)]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    exact add_mem_polySpace4 (k + 1) _ _ _ _
      ((isTwoSidedHSubspace_polySpace (k + 1)).const_mul_mem a
        (subset_twoSidedHSpan _ ⟨g, hg, 0, m, n, rfl⟩))
      ((isTwoSidedHSubspace_polySpace (k + 1)).const_mul_mem a
        (subset_twoSidedHSpan _ ⟨g, hg, 1, m, n, rfl⟩))
      ((isTwoSidedHSubspace_polySpace (k + 1)).const_mul_mem a
        (subset_twoSidedHSpan _ ⟨g, hg, 2, m, n, rfl⟩))
      ((isTwoSidedHSubspace_polySpace (k + 1)).const_mul_mem a
        (subset_twoSidedHSpan _ ⟨g, hg, 3, m, n, rfl⟩))
  rw [const_eq_sum_sigUnit c]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  exact add_mem_polySpace4 (k + 1) _ _ _ _ (hunit 0) (hunit 1) (hunit 2) (hunit 3)

/-- Proposition `\label{prop4.8}`:
`\mathbb{H}^{k+1}[q^*, q] = \mathrm{span}_{\mathbb{R}} (\mathbb{H}^k[q^*, q] \cdot `
`\mathbb{H}^0[q^*, q])`. -/
theorem polySpace_succ_eq_span_mul (k : ℕ) :
    polySpace (k + 1) =
      Submodule.span ℝ { h : C(ℍ, ℍ) | ∃ f ∈ polySpace k, ∃ g ∈ basicPolySpace, h = f * g } := by
  apply le_antisymm
  · rw [polySpace_def, twoSidedHSpan_def, Submodule.span_le]
    rintro _ ⟨a, b, _, ⟨g, hg, s, m, n, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨ContinuousMap.const ℍ a * g,
      (isTwoSidedHSubspace_polySpace k).const_mul_mem a (subset_twoSidedHSpan _ hg),
      ContinuousMap.const ℍ (sigUnit s) * basicMonomial m n * ContinuousMap.const ℍ b,
      isTwoSidedHSubspace_basicPolySpace.const_mul_mul_const_mem (sigUnit s) b
        (basicMonomial_mem_basicPolySpace m n), by simp only [mul_assoc]⟩
  · rw [Submodule.span_le]
    rintro _ ⟨f, hf, g, hg, rfl⟩
    rw [basicPolySpace_def, twoSidedHSpan_def] at hg
    change g ∈ (polySpace (k + 1)).comap (LinearMap.mulLeft ℝ f)
    refine (Submodule.span_le.mpr ?_) hg
    rintro _ ⟨c, d, _, ⟨⟨m, n⟩, rfl⟩, rfl⟩
    change f * (ContinuousMap.const ℍ c * basicMonomial m n * ContinuousMap.const ℍ d) ∈
      polySpace (k + 1)
    rw [show f * (ContinuousMap.const ℍ c * basicMonomial m n * ContinuousMap.const ℍ d) =
      (f * ContinuousMap.const ℍ c * basicMonomial m n) * ContinuousMap.const ℍ d by
        simp only [mul_assoc]]
    exact (isTwoSidedHSubspace_polySpace (k + 1)).mul_const_mem
      (polySpace_mul_const_mul_basicMonomial k hf c m n) d

theorem mem_polySpace_succ_iff (k : ℕ) {h : C(ℍ, ℍ)} :
    h ∈ polySpace (k + 1) ↔
      ∃ (N : ℕ) (f g : Fin N → C(ℍ, ℍ)),
        (∀ i, f i ∈ polySpace k) ∧ (∀ i, g i ∈ basicPolySpace) ∧ h = ∑ i, f i * g i := by
  rw [polySpace_succ_eq_span_mul]
  constructor
  · intro hh
    induction hh using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨f, hf, g, hg, rfl⟩
      exact ⟨1, fun _ ↦ f, fun _ ↦ g, fun _ ↦ hf, fun _ ↦ hg, by simp⟩
    | zero => exact ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩
    | add _ _ _ _ ihx ihy =>
      rcases ihx with ⟨N, fx, gx, hfx, hgx, rfl⟩
      rcases ihy with ⟨M, fy, gy, hfy, hgy, rfl⟩
      refine ⟨N + M, Fin.append fx fy, Fin.append gx gy, ?_, ?_, ?_⟩
      · intro i; refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp [hfx, hfy]
      · intro i; refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp [hgx, hgy]
      · rw [Fin.sum_univ_add]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
          (Finset.sum_congr rfl fun j _ ↦ ?_) <;> simp
    | smul r _ _ ihx =>
      rcases ihx with ⟨N, f, g, hf, hg, rfl⟩
      refine ⟨N, fun i ↦ r • f i, g, fun i ↦ (polySpace k).smul_mem r (hf i), hg, ?_⟩
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (smul_mul_assoc r (f i) (g i)).symm
  · rintro ⟨N, f, g, hf, hg, rfl⟩
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨f i, hf i, g i, hg i, rfl⟩

private lemma basicMonomial_mul_const_mul_polyGen (k m n : ℕ) (s : Fin 4) {g : C(ℍ, ℍ)}
    (hg : g ∈ polyGen k) :
    basicMonomial m n * ContinuousMap.const ℍ (sigUnit s) * g ∈ polySpace (k + 1) := by
  induction k generalizing m n g s with
  | zero =>
    rcases hg with ⟨⟨a, b⟩, rfl⟩
    exact subset_twoSidedHSpan _ ⟨basicMonomial m n, ⟨(m, n), rfl⟩, s, a, b, rfl⟩
  | succ k ih =>
    rcases hg with ⟨g₀, hg₀, t, a, b, rfl⟩
    rw [show basicMonomial m n * ContinuousMap.const ℍ (sigUnit s) *
        (g₀ * ContinuousMap.const ℍ (sigUnit t) * basicMonomial a b) =
        (basicMonomial m n * ContinuousMap.const ℍ (sigUnit s) * g₀) *
          ContinuousMap.const ℍ (sigUnit t) * basicMonomial a b by simp only [mul_assoc]]
    exact polySpace_mul_const_mul_basicMonomial (k + 1) (ih m n s hg₀) (sigUnit t) a b

private lemma basicMonomial_mul_const_mul_polySpace (k m n : ℕ) (c : ℍ) {f : C(ℍ, ℍ)}
    (hf : f ∈ polySpace k) :
    basicMonomial m n * ContinuousMap.const ℍ c * f ∈ polySpace (k + 1) := by
  have hunit (s : Fin 4) : basicMonomial m n * ContinuousMap.const ℍ (sigUnit s) * f ∈
      polySpace (k + 1) := by
    rw [polySpace_def, twoSidedHSpan_def] at hf
    change f ∈ (polySpace (k + 1)).comap
      (LinearMap.mulLeft ℝ (basicMonomial m n * ContinuousMap.const ℍ (sigUnit s)))
    refine (Submodule.span_le.mpr ?_) hf
    rintro _ ⟨a, b, g, hg, rfl⟩
    change basicMonomial m n * ContinuousMap.const ℍ (sigUnit s) *
        (ContinuousMap.const ℍ a * g * ContinuousMap.const ℍ b) ∈ polySpace (k + 1)
    rw [show basicMonomial m n * ContinuousMap.const ℍ (sigUnit s) *
        (ContinuousMap.const ℍ a * g * ContinuousMap.const ℍ b) =
        (basicMonomial m n * ContinuousMap.const ℍ (sigUnit s * a) * g) *
          ContinuousMap.const ℍ b from ContinuousMap.ext fun _ ↦ by simp [mul_assoc]]
    refine (isTwoSidedHSubspace_polySpace (k + 1)).mul_const_mem ?_ b
    rw [const_eq_sum_sigUnit (sigUnit s * a)]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    exact add_mem_polySpace4 (k + 1) _ _ _ _
      (basicMonomial_mul_const_mul_polyGen k m n 0 hg)
      (basicMonomial_mul_const_mul_polyGen k m n 1 hg)
      (basicMonomial_mul_const_mul_polyGen k m n 2 hg)
      (basicMonomial_mul_const_mul_polyGen k m n 3 hg)
  rw [const_eq_sum_sigUnit c]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  exact add_mem_polySpace4 (k + 1) _ _ _ _ (hunit 0) (hunit 1) (hunit 2) (hunit 3)

private lemma basicPolySpace_mul_polySpace_mem (k : ℕ) {g f : C(ℍ, ℍ)}
    (hg : g ∈ basicPolySpace) (hf : f ∈ polySpace k) : g * f ∈ polySpace (k + 1) := by
  rw [basicPolySpace_def, twoSidedHSpan_def] at hg
  change g ∈ (polySpace (k + 1)).comap (LinearMap.mulRight ℝ f)
  refine (Submodule.span_le.mpr ?_) hg
  rintro _ ⟨a, b, _, ⟨⟨m, n⟩, rfl⟩, rfl⟩
  change ContinuousMap.const ℍ a * basicMonomial m n * ContinuousMap.const ℍ b * f ∈
    polySpace (k + 1)
  rw [show ContinuousMap.const ℍ a * basicMonomial m n * ContinuousMap.const ℍ b * f =
      ContinuousMap.const ℍ a * (basicMonomial m n * ContinuousMap.const ℍ b * f) by
        simp only [mul_assoc]]
  exact (isTwoSidedHSubspace_polySpace (k + 1)).const_mul_mem a
    (basicMonomial_mul_const_mul_polySpace k m n b hf)

/-- `∗`-invariance of `\mathbb{H}^k[q^*, q]`. -/
theorem isStarInvariant_polySpace (k : ℕ) : IsStarInvariant (polySpace k) := by
  induction k with
  | zero => rw [polySpace_zero]; exact isStarInvariant_basicPolySpace
  | succ k ih =>
    rw [isStarInvariant_iff]
    intro h hh
    rw [polySpace_succ_eq_span_mul] at hh
    induction hh using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨f, hf, g, hg, rfl⟩
      rw [star_mul]
      exact basicPolySpace_mul_polySpace_mem k (isStarInvariant_basicPolySpace.star_mem hg)
        (ih.star_mem hf)
    | zero => simp
    | add _ _ _ _ ihx ihy => rw [star_add]; exact (polySpace (k + 1)).add_mem ihx ihy
    | smul r x _ ihx =>
      rw [show star (r • x) = r • star x from ContinuousMap.ext fun q ↦ by simp]
      exact (polySpace (k + 1)).smul_mem r ihx

/-- Lemma `\label{frep}`: each `f ∈ \mathbb{H}^k[q^*, q]` has unique components
`f_0, f_1, f_2, f_3 ∈ \mathbb{H}^k[q^*, q]_{\mathrm{her}}` with
`f = f_0 + i f_1 + j f_2 + k f_3`. -/
theorem mem_polySpace_iff_herParts (k : ℕ) {f : C(ℍ, ℍ)} :
    f ∈ polySpace k ↔
      herPartZero f ∈ hermitianPart (polySpace k) ∧
        herPartOne f ∈ hermitianPart (polySpace k) ∧
        herPartTwo f ∈ hermitianPart (polySpace k) ∧
        herPartThree f ∈ hermitianPart (polySpace k) := by
  constructor
  · exact herPart_mem_hermitianPart (isStarInvariant_polySpace k) (isTwoSidedHSubspace_polySpace k)
  · rintro ⟨h0, h1, h2, h3⟩
    rw [eq_sum_herParts f]
    exact (polySpace k).add_mem ((polySpace k).add_mem ((polySpace k).add_mem
      (toQuatCMap_mem_of_mem_hermitianPart h0)
      ((isTwoSidedHSubspace_polySpace k).const_mul_mem qI
        (toQuatCMap_mem_of_mem_hermitianPart h1)))
      ((isTwoSidedHSubspace_polySpace k).const_mul_mem qJ
        (toQuatCMap_mem_of_mem_hermitianPart h2)))
      ((isTwoSidedHSubspace_polySpace k).const_mul_mem qK
        (toQuatCMap_mem_of_mem_hermitianPart h3))

theorem polySpace_eq_sum_herParts (k : ℕ) :
    polySpace k =
      (hermitianPart (polySpace k)).map toQuatCMap.toLinearMap ⊔
        (hermitianPart (polySpace k)).map
          ((LinearMap.mulLeft ℝ (ContinuousMap.const ℍ qI)).comp toQuatCMap.toLinearMap) ⊔
        (hermitianPart (polySpace k)).map
          ((LinearMap.mulLeft ℝ (ContinuousMap.const ℍ qJ)).comp toQuatCMap.toLinearMap) ⊔
        (hermitianPart (polySpace k)).map
          ((LinearMap.mulLeft ℝ (ContinuousMap.const ℍ qK)).comp toQuatCMap.toLinearMap) := by
  apply le_antisymm
  · intro f hf
    obtain ⟨h0, h1, h2, h3⟩ := (mem_polySpace_iff_herParts k).mp hf
    rw [eq_sum_herParts f]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.mem_map_of_mem h0))))
      (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right
        (Submodule.mem_map_of_mem h1)))))
      (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_map_of_mem h2))))
      (Submodule.mem_sup_right (Submodule.mem_map_of_mem h3))
  · refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_ <;> rintro _ ⟨g, hg, rfl⟩
    · exact toQuatCMap_mem_of_mem_hermitianPart hg
    · exact (isTwoSidedHSubspace_polySpace k).const_mul_mem qI
        (toQuatCMap_mem_of_mem_hermitianPart hg)
    · exact (isTwoSidedHSubspace_polySpace k).const_mul_mem qJ
        (toQuatCMap_mem_of_mem_hermitianPart hg)
    · exact (isTwoSidedHSubspace_polySpace k).const_mul_mem qK
        (toQuatCMap_mem_of_mem_hermitianPart hg)

/-- Lemma `\label{lem4.10}`:
`\mathbb{H}^{k+1}[q^*, q]_{\mathrm{her}} = \mathrm{span}_{\mathbb{R}}`
`(\mathbb{H}^k[q^*, q]_{\mathrm{her}} \cdot \mathbb{H}^0[q^*, q]_{\mathrm{her}})`. -/
theorem hermitianPart_polySpace_succ (k : ℕ) :
    hermitianPart (polySpace (k + 1)) =
      Submodule.span ℝ { h : C(ℍ, ℝ) |
        ∃ f ∈ hermitianPart (polySpace k), ∃ g ∈ hermitianPart basicPolySpace, h = f * g } := by
  let S := Submodule.span ℝ { h : C(ℍ, ℝ) |
    ∃ f ∈ hermitianPart (polySpace k), ∃ g ∈ hermitianPart basicPolySpace, h = f * g }
  apply le_antisymm
  · intro h hh
    have hh_img : h ∈ (hermitianPart (polySpace (k + 1)) : Set C(ℍ, ℝ)) := hh
    rw [hermitianPart_eq_image_reCoord (isStarInvariant_polySpace (k + 1))] at hh_img
    rcases hh_img with ⟨u, hu, rfl⟩
    rw [polySpace_succ_eq_span_mul] at hu
    change u ∈ S.comap reCoordCMap
    refine (Submodule.span_le.mpr ?_) hu
    rintro _ ⟨f, hf, g, hg, rfl⟩
    obtain ⟨hf0, hf1, hf2, hf3⟩ := (mem_polySpace_iff_herParts k).mp hf
    obtain ⟨hg0, hg1, hg2, hg3⟩ := herPart_mem_hermitianPart
      isStarInvariant_basicPolySpace isTwoSidedHSubspace_basicPolySpace hg
    have hfg : reCoordCMap (f * g) = herPartZero f * herPartZero g -
        herPartOne f * herPartOne g - herPartTwo f * herPartTwo g -
        herPartThree f * herPartThree g := ContinuousMap.ext fun q ↦ by
      have hfq := congrArg (· q) (eq_sum_herParts f)
      have hgq := congrArg (· q) (eq_sum_herParts g)
      simp only [reCoordCMap_apply, ContinuousMap.mul_apply, ContinuousMap.sub_apply,
        ContinuousMap.add_apply, ContinuousMap.const_apply, toQuatCMap_apply] at hfq hgq ⊢
      nth_rw 1 [hfq, hgq]
      simp [qI_def, qJ_def, qK_def]
    change reCoordCMap (f * g) ∈ S
    rw [hfg]
    exact Submodule.sub_mem S (Submodule.sub_mem S (Submodule.sub_mem S
      (Submodule.subset_span ⟨_, hf0, _, hg0, rfl⟩)
      (Submodule.subset_span ⟨_, hf1, _, hg1, rfl⟩))
      (Submodule.subset_span ⟨_, hf2, _, hg2, rfl⟩))
      (Submodule.subset_span ⟨_, hf3, _, hg3, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨f, hf, g, hg, rfl⟩
    change f * g ∈ hermitianPart (polySpace (k + 1))
    rw [mem_hermitianPart_iff, map_mul, polySpace_succ_eq_span_mul]
    exact Submodule.subset_span ⟨toQuatCMap f, toQuatCMap_mem_of_mem_hermitianPart hf,
      toQuatCMap g, toQuatCMap_mem_of_mem_hermitianPart hg, rfl⟩

/-- Monomial `x_1^{α_0} x_2^{α_1} x_3^{α_2}` in `C(ℍ, ℝ)` (`\ref{eq41}`). -/
def imagMonom (α : Fin 3 → ℕ) : C(ℍ, ℝ) :=
  coordCMap 1 ^ α 0 * coordCMap 2 ^ α 1 * coordCMap 3 ^ α 2

lemma imagMonom_def (α : Fin 3 → ℕ) :
    imagMonom α = coordCMap 1 ^ α 0 * coordCMap 2 ^ α 1 * coordCMap 3 ^ α 2 := by rfl

@[simp, grind =] theorem imagMonom_apply (α : Fin 3 → ℕ) (q : ℍ) :
    imagMonom α q = q.imI ^ α 0 * q.imJ ^ α 1 * q.imK ^ α 2 := by rfl

@[simp] theorem imagMonom_zero : imagMonom 0 = 1 := by ext q; simp [imagMonom_apply]

private lemma imagMonom_mul_coord (α : Fin 3 → ℕ) (j : Fin 3) :
    imagMonom α * coordCMap ⟨j.1 + 1, by omega⟩ =
      imagMonom (Function.update α j (α j + 1)) := by
  ext q; fin_cases j <;> simp [ContinuousMap.mul_apply, imagMonom_apply, pow_succ] <;> ring

/-- Multi-index finset `{ α : Fin 3 → ℕ | α 0 + α 1 + α 2 ≤ k + 1 }`. -/
def multiIdxFinset (k : ℕ) : Finset (Fin 3 → ℕ) :=
  (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (k + 2)).filter
    fun α ↦ α 0 + α 1 + α 2 ≤ k + 1

@[simp, grind =] theorem mem_multiIdxFinset_iff {k : ℕ} {α : Fin 3 → ℕ} :
    α ∈ multiIdxFinset k ↔ α 0 + α 1 + α 2 ≤ k + 1 := by
  simp only [multiIdxFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ ?_, h⟩⟩
  fin_cases j
  · change α 0 < k + 2; omega
  · change α 1 < k + 2; omega
  · change α 2 < k + 2; omega

private lemma imagMonom_basis_coord (j : Fin 3) :
    coordCMap ⟨j.1 + 1, by omega⟩ = imagMonom (Pi.single j 1) := by
  ext q; fin_cases j <;> simp [imagMonom_apply]

private lemma zero_sum_fin3 {α : Fin 3 → ℕ} (h : α 0 + α 1 + α 2 ≤ 1) :
    α = 0 ∨ α = Pi.single 0 1 ∨ α = Pi.single 1 1 ∨ α = Pi.single 2 1 := by
  have ha0 : α 0 = 0 ∨ α 0 = 1 := by omega
  have ha1 : α 1 = 0 ∨ α 1 = 1 := by omega
  have ha2 : α 2 = 0 ∨ α 2 = 1 := by omega
  rcases ha0 with h0 | h0 <;> rcases ha1 with h1 | h1 <;> rcases ha2 with h2 | h2
  · left; ext j; fin_cases j <;> assumption
  · right; right; right; ext j; fin_cases j <;> simp [*]
  · right; right; left; ext j; fin_cases j <;> simp [*]
  · omega
  · right; left; ext j; fin_cases j <;> simp [*]
  · omega
  · omega
  · omega

/-- Repaired Theorem `\label{herhk}` (replacing the printed typo `x_3^3` at lines 1294, 1301
with `x_3^2`, i.e., `symmPolySubalg`):
`\mathbb{H}^k[q^*, q]_{\mathrm{her}} = `
`\sum_{|\alpha| \le k+1} x^\alpha \mathbb{R}[x_0, x_1^2 + x_2^2 + x_3^2]`. -/
theorem hermitianPart_polySpace (k : ℕ) :
    hermitianPart (polySpace k) =
      ⨆ α ∈ multiIdxFinset k,
        symmPolySubalg.toSubmodule.map (LinearMap.mulLeft ℝ (imagMonom α)) := by
  induction k with
  | zero =>
    rw [polySpace_zero, hermitianPart_basicPolySpace]
    have hcoord_le (j : Fin 3) :
        symmPolySubalg.toSubmodule.map (LinearMap.mulLeft ℝ (coordCMap ⟨j.1 + 1, by omega⟩)) ≤
          ⨆ α ∈ multiIdxFinset 0,
            symmPolySubalg.toSubmodule.map (LinearMap.mulLeft ℝ (imagMonom α)) := by
      refine le_iSup₂_of_le (Pi.single j 1) (mem_multiIdxFinset_iff.mpr (by fin_cases j <;> simp))
        ?_
      rintro _ ⟨f, hf, rfl⟩
      exact ⟨f, hf, by
        change imagMonom (Pi.single j 1) * f = coordCMap ⟨j.1 + 1, by omega⟩ * f
        rw [← imagMonom_basis_coord j]⟩
    apply le_antisymm
    · refine sup_le (sup_le (sup_le ?_ (hcoord_le 0)) (hcoord_le 1)) (hcoord_le 2)
      refine le_iSup₂_of_le (0 : Fin 3 → ℕ) (mem_multiIdxFinset_iff.mpr (by simp)) ?_
      exact fun f hf ↦ ⟨f, hf, by simp⟩
    · refine iSup₂_le fun α hα ↦ ?_
      rw [mem_multiIdxFinset_iff] at hα
      rintro _ ⟨f, hf, rfl⟩
      change imagMonom α * f ∈ _
      rcases zero_sum_fin3 hα with rfl | rfl | rfl | rfl
      · rw [imagMonom_zero, one_mul]
        exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left hf))
      · rw [← imagMonom_basis_coord 0]
        exact Submodule.mem_sup_left (Submodule.mem_sup_left
          (Submodule.mem_sup_right (Submodule.mem_map_of_mem hf)))
      · rw [← imagMonom_basis_coord 1]
        exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_map_of_mem hf))
      · rw [← imagMonom_basis_coord 2]
        exact Submodule.mem_sup_right (Submodule.mem_map_of_mem hf)
  | succ k ih =>
    rw [hermitianPart_polySpace_succ, ih, hermitianPart_basicPolySpace]
    let T := ⨆ β ∈ multiIdxFinset (k + 1),
      symmPolySubalg.toSubmodule.map (LinearMap.mulLeft ℝ (imagMonom β))
    let B := symmPolySubalg.toSubmodule ⊔
      (symmPolySubalg.toSubmodule.map (LinearMap.mulLeft ℝ (coordCMap 1))) ⊔
      (symmPolySubalg.toSubmodule.map (LinearMap.mulLeft ℝ (coordCMap 2))) ⊔
      (symmPolySubalg.toSubmodule.map (LinearMap.mulLeft ℝ (coordCMap 3)))
    change Submodule.span ℝ { h : C(ℍ, ℝ) | ∃ f ∈ (⨆ α ∈ multiIdxFinset k,
        symmPolySubalg.toSubmodule.map (LinearMap.mulLeft ℝ (imagMonom α))),
        ∃ g ∈ B, h = f * g } = T
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨f, hf, g, hg, rfl⟩
      have hmul_gen : ∀ α ∈ multiIdxFinset k, ∀ p ∈ symmPolySubalg.toSubmodule,
          (imagMonom α * p) * g ∈ T := by
        intro α hα p hp
        rw [mem_multiIdxFinset_iff] at hα
        rcases Submodule.mem_sup.mp hg with ⟨a, ha, b, hb, rfl⟩
        rcases Submodule.mem_sup.mp ha with ⟨c, hc, d, hd, rfl⟩
        rcases Submodule.mem_sup.mp hc with ⟨q₀, hq₀, e, he, rfl⟩
        rcases Submodule.mem_map.mp he with ⟨q₁, hq₁, rfl⟩
        rcases Submodule.mem_map.mp hd with ⟨q₂, hq₂, rfl⟩
        rcases Submodule.mem_map.mp hb with ⟨q₃, hq₃, rfl⟩
        have h0 : (imagMonom α * p) * q₀ ∈ T := by
          refine Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem
            (mem_multiIdxFinset_iff.mpr (by omega)) ?_)
          rw [mul_assoc]
          exact Submodule.mem_map_of_mem (symmPolySubalg.mul_mem hp hq₀)
        have hcoord (j : Fin 3) {q : C(ℍ, ℝ)} (hq : q ∈ symmPolySubalg.toSubmodule) :
            (imagMonom α * p) * (coordCMap ⟨j.1 + 1, by omega⟩ * q) ∈ T := by
          let β := Function.update α j (α j + 1)
          have hβ : β ∈ multiIdxFinset (k + 1) := by
            rw [mem_multiIdxFinset_iff]
            fin_cases j <;> simp [β] <;> omega
          refine Submodule.mem_iSup_of_mem β (Submodule.mem_iSup_of_mem hβ ?_)
          rw [show (imagMonom α * p) * (coordCMap ⟨j.1 + 1, by omega⟩ * q) =
              imagMonom β * (p * q) by rw [← imagMonom_mul_coord α j]; ring]
          exact Submodule.mem_map_of_mem (symmPolySubalg.mul_mem hp hq)
        simp only [mul_add]
        exact T.add_mem (T.add_mem (T.add_mem h0 (hcoord 0 hq₁)) (hcoord 1 hq₂)) (hcoord 2 hq₃)
      have hle : (⨆ α ∈ multiIdxFinset k,
          symmPolySubalg.toSubmodule.map (LinearMap.mulLeft ℝ (imagMonom α))) ≤
          T.comap (LinearMap.mulRight ℝ g) :=
        iSup₂_le fun α hα _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ hmul_gen α hα p hp
      exact hle hf
    · refine iSup₂_le fun β hβ ↦ ?_
      rw [mem_multiIdxFinset_iff] at hβ
      rintro _ ⟨p, hp, rfl⟩
      change imagMonom β * p ∈ _
      by_cases hle : β 0 + β 1 + β 2 ≤ k + 1
      · have hf : imagMonom β * p ∈ ⨆ α ∈ multiIdxFinset k,
            symmPolySubalg.toSubmodule.map (LinearMap.mulLeft ℝ (imagMonom α)) :=
          Submodule.mem_iSup_of_mem β (Submodule.mem_iSup_of_mem
            (mem_multiIdxFinset_iff.mpr hle) (Submodule.mem_map_of_mem hp))
        have hg : (1 : C(ℍ, ℝ)) ∈ B :=
          Submodule.mem_sup_left (Submodule.mem_sup_left
            (Submodule.mem_sup_left symmPolySubalg.one_mem))
        have hmem : (imagMonom β * p) * 1 ∈
            Submodule.span ℝ { h : C(ℍ, ℝ) | ∃ f ∈ (⨆ α ∈ multiIdxFinset k,
              symmPolySubalg.toSubmodule.map (LinearMap.mulLeft ℝ (imagMonom α))),
              ∃ g ∈ B, h = f * g } :=
          Submodule.subset_span ⟨imagMonom β * p, hf, 1, hg, rfl⟩
        simpa [mul_one] using hmem
      · have hgt : β 0 + β 1 + β 2 = k + 2 := by omega
        have hex : ∃ j : Fin 3, 1 ≤ β j := by
          by_contra! hzero; have h0 := hzero 0; have h1 := hzero 1; have h2 := hzero 2; omega
        rcases hex with ⟨j, hj⟩
        let α := Function.update β j (β j - 1)
        have hα : α ∈ multiIdxFinset k := by
          rw [mem_multiIdxFinset_iff]
          fin_cases j
          · change (β 0 - 1) + β 1 + β 2 ≤ k + 1; have : 1 ≤ β 0 := hj; omega
          · change β 0 + (β 1 - 1) + β 2 ≤ k + 1; have : 1 ≤ β 1 := hj; omega
          · change β 0 + β 1 + (β 2 - 1) ≤ k + 1; have : 1 ≤ β 2 := hj; omega
        have hfac : imagMonom α * coordCMap ⟨j.1 + 1, by omega⟩ = imagMonom β := by
          rw [imagMonom_mul_coord]; congr 1; ext i
          by_cases hi : i = j
          · subst hi; simp [α]; omega
          · simp [α, hi]
        have hf : imagMonom α * p ∈ ⨆ α' ∈ multiIdxFinset k,
            symmPolySubalg.toSubmodule.map (LinearMap.mulLeft ℝ (imagMonom α')) :=
          Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem hα (Submodule.mem_map_of_mem hp))
        have hg : coordCMap ⟨j.1 + 1, by omega⟩ ∈ B := by
          have hone : (1 : C(ℍ, ℝ)) ∈ symmPolySubalg.toSubmodule := symmPolySubalg.one_mem
          fin_cases j
          · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right
              (Submodule.mem_map.mpr ⟨1, hone, by simp⟩)))
          · exact Submodule.mem_sup_left (Submodule.mem_sup_right
              (Submodule.mem_map.mpr ⟨1, hone, by simp⟩))
          · exact Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨1, hone, by simp⟩)
        rw [show imagMonom β * p = (imagMonom α * p) * coordCMap ⟨j.1 + 1, by omega⟩ by
          rw [← hfac]; ring]
        exact Submodule.subset_span ⟨imagMonom α * p, hf, coordCMap ⟨j.1 + 1, by omega⟩, hg, rfl⟩

theorem mem_hermitianPart_polySpace_iff (k : ℕ) {f : C(ℍ, ℝ)} :
    f ∈ hermitianPart (polySpace k) ↔
      ∃ p : multiIdxFinset k → C(ℍ, ℝ),
        (∀ α, p α ∈ symmPolySubalg) ∧ f = ∑ α : multiIdxFinset k, imagMonom α.1 * p α := by
  rw [hermitianPart_polySpace]
  constructor
  · intro hf
    have hf' : f ∈ ⨆ α : multiIdxFinset k,
        symmPolySubalg.toSubmodule.map (LinearMap.mulLeft ℝ (imagMonom α.1)) := by
      have hbi : (⨆ α ∈ multiIdxFinset k,
          symmPolySubalg.toSubmodule.map (LinearMap.mulLeft ℝ (imagMonom α))) =
          ⨆ α : multiIdxFinset k,
            symmPolySubalg.toSubmodule.map (LinearMap.mulLeft ℝ (imagMonom α.1)) := iSup_subtype'
      rwa [← hbi]
    rw [Submodule.mem_iSup_iff_exists_finsupp] at hf'
    rcases hf' with ⟨c, hc, rfl⟩
    have hcoeff : ∀ α : multiIdxFinset k,
        ∃ q ∈ symmPolySubalg, (c α : C(ℍ, ℝ)) = imagMonom α.1 * q := fun α ↦ by
      rcases Submodule.mem_map.mp (hc α) with ⟨q, hq, hqe⟩; exact ⟨q, hq, hqe.symm⟩
    choose p hp hpeq using hcoeff
    refine ⟨p, hp, ?_⟩
    rw [Finsupp.sum_of_support_subset c (Finset.subset_univ c.support) _ (fun _ _ ↦ rfl)]
    exact Finset.sum_congr rfl fun α _ ↦ hpeq α
  · rintro ⟨p, hp, rfl⟩
    exact Submodule.sum_mem _ fun α _ ↦ Submodule.mem_iSup_of_mem α.1
      (Submodule.mem_iSup_of_mem α.2 (Submodule.mem_map_of_mem (hp α)))

theorem symmPolySubalg_mem_hermitianPart_polySpace (k : ℕ) {p : C(ℍ, ℝ)}
    (hp : p ∈ symmPolySubalg) : p ∈ hermitianPart (polySpace k) := by
  rw [hermitianPart_polySpace]
  exact Submodule.mem_iSup_of_mem (0 : Fin 3 → ℕ)
    (Submodule.mem_iSup_of_mem (mem_multiIdxFinset_iff.mpr (by simp)) ⟨p, hp, by simp⟩)

theorem symmPolySubalg_mul_mem_hermitianPart_polySpace (k : ℕ) {f p : C(ℍ, ℝ)}
    (hf : f ∈ hermitianPart (polySpace k)) (hp : p ∈ symmPolySubalg) :
    f * p ∈ hermitianPart (polySpace k) := by
  rw [mem_hermitianPart_polySpace_iff] at hf ⊢
  rcases hf with ⟨q, hq, rfl⟩
  refine ⟨fun α ↦ q α * p, fun α ↦ symmPolySubalg.mul_mem (hq α) hp, ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun α _ ↦ mul_assoc _ _ _

end IntermediatePolySpaces

/-! ### 4. Full polynomial `∗`-algebra `\mathbb{H}^\infty[q^*, q]` -/

section FullPolySpace

private lemma polySpace_mul_mem (k l : ℕ) {f g : C(ℍ, ℍ)}
    (hf : f ∈ polySpace k) (hg : g ∈ polySpace l) : f * g ∈ polySpace (k + l + 1) := by
  induction l generalizing g with
  | zero =>
    rw [polySpace_zero] at hg
    rw [polySpace_succ_eq_span_mul (k + 0)]
    exact Submodule.subset_span ⟨f, hf, g, hg, rfl⟩
  | succ l ih =>
    rw [polySpace_succ_eq_span_mul] at hg
    induction hg using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨u, hu, v, hv, rfl⟩
      rw [← mul_assoc, show k + (l + 1) + 1 = (k + l + 1) + 1 by omega,
        polySpace_succ_eq_span_mul]
      exact Submodule.subset_span ⟨f * u, ih hu, v, hv, rfl⟩
    | zero => simp
    | add _ _ _ _ ihx ihy => rw [mul_add]; exact (polySpace _).add_mem ihx ihy
    | smul r _ _ ihx => rw [mul_smul_comm]; exact (polySpace _).smul_mem r ihx

private lemma mem_iSup_polySpace_iff {f : C(ℍ, ℍ)} :
    f ∈ (⨆ k : ℕ, polySpace k : Submodule ℝ C(ℍ, ℍ)) ↔ ∃ k : ℕ, f ∈ polySpace k :=
  Submodule.mem_iSup_of_directed polySpace (Monotone.directed_le fun _ _ h ↦ polySpace_mono h)

/-- The full quaternionic polynomial `∗`-subalgebra `\mathbb{H}^\infty[q^*, q]` inside `C(ℍ, ℍ)`. -/
def fullPolySubalg : QuatStarSubalgebra where
  toSubalgebra :=
    { carrier := (⨆ k : ℕ, polySpace k : Submodule ℝ C(ℍ, ℍ))
      mul_mem' := fun hf hg ↦ by
        rcases mem_iSup_polySpace_iff.mp hf with ⟨k, hk⟩
        rcases mem_iSup_polySpace_iff.mp hg with ⟨l, hl⟩
        exact mem_iSup_polySpace_iff.mpr ⟨k + l + 1, polySpace_mul_mem k l hk hl⟩
      one_mem' := mem_iSup_polySpace_iff.mpr ⟨0, one_mem_polySpace 0⟩
      add_mem' := (⨆ k : ℕ, polySpace k).add_mem
      zero_mem' := (⨆ k : ℕ, polySpace k).zero_mem
      algebraMap_mem' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact (⨆ k : ℕ, polySpace k).smul_mem r
          (mem_iSup_polySpace_iff.mpr ⟨0, one_mem_polySpace 0⟩) }
  star_mem' f hf := by
    rcases mem_iSup_polySpace_iff.mp hf with ⟨k, hk⟩
    exact mem_iSup_polySpace_iff.mpr ⟨k, (isStarInvariant_polySpace k).star_mem hk⟩

theorem fullPolySubalg_toSubmodule :
    fullPolySubalg.toSubalgebra.toSubmodule = ⨆ k : ℕ, polySpace k := by ext f; rfl

theorem isTwoSidedHSubspace_fullPolySubalg :
    IsTwoSidedHSubspace fullPolySubalg.toSubalgebra.toSubmodule := by
  rw [isTwoSidedHSubspace_iff]; intro a b f hf
  change ContinuousMap.const ℍ a * f * ContinuousMap.const ℍ b ∈ ⨆ k : ℕ, polySpace k
  rcases mem_iSup_polySpace_iff.mp hf with ⟨k, hk⟩
  exact mem_iSup_polySpace_iff.mpr
    ⟨k, (isTwoSidedHSubspace_polySpace k).const_mul_mul_const_mem a b hk⟩

/-- Unified polynomial space `\mathbb{H}^k[q^*, q]` indexed by `k : ℕ∞` (`ℕ₀ ∪ {∞}`). -/
def polySpaceWithTop : ℕ∞ → Submodule ℝ C(ℍ, ℍ)
  | (k : ℕ) => polySpace k
  | ⊤ => fullPolySubalg.toSubalgebra.toSubmodule

@[simp] theorem polySpaceWithTop_natCast (k : ℕ) :
    polySpaceWithTop (k : ℕ∞) = polySpace k := by rfl

@[simp] theorem polySpaceWithTop_top :
    polySpaceWithTop ⊤ = fullPolySubalg.toSubalgebra.toSubmodule := by rfl

theorem isTwoSidedHSubspace_polySpaceWithTop : ∀ k : ℕ∞, IsTwoSidedHSubspace (polySpaceWithTop k)
  | ⊤ => isTwoSidedHSubspace_fullPolySubalg
  | (k : ℕ) => isTwoSidedHSubspace_polySpace k

theorem isStarInvariant_polySpaceWithTop : ∀ k : ℕ∞, IsStarInvariant (polySpaceWithTop k)
  | ⊤ => fullPolySubalg.isStarInvariant
  | (k : ℕ) => isStarInvariant_polySpace k

theorem polySpaceWithTop_mono {k l : ℕ∞} (hkl : k ≤ l) :
    polySpaceWithTop k ≤ polySpaceWithTop l := by
  cases k with
  | top => have htop : l = ⊤ := top_unique hkl; subst htop; exact le_rfl
  | coe k =>
    cases l with
    | top => exact fun f hf ↦ mem_iSup_polySpace_iff.mpr ⟨k, hf⟩
    | coe l => exact polySpace_mono (Nat.cast_le.mp hkl)

theorem normSqCMap_add_one_mem_hermitianPart (k : ℕ∞) :
    normSqCMap + 1 ∈ hermitianPart (polySpaceWithTop k) :=
  hermitianPart_mono (polySpaceWithTop_mono bot_le)
    (symmPolySubalg_mem_hermitianPart_polySpace 0
      (symmPolySubalg.add_mem normSqCMap_mem_symmPolySubalg symmPolySubalg.one_mem))

/-- Theorem `\label{herinfty}`:
`\mathbb{H}^\infty[q^*, q]_{\mathrm{her}} = \mathbb{R}[x_0, x_1, x_2, x_3]`. -/
theorem hermitianPart_fullPolySpace :
    hermitianPart (polySpaceWithTop ⊤) = mvPolyToCMap.range.toSubmodule := by
  apply le_antisymm
  · intro f hf
    rw [mem_hermitianPart_iff, polySpaceWithTop_top, fullPolySubalg_toSubmodule] at hf
    rcases mem_iSup_polySpace_iff.mp hf with ⟨k, hk⟩
    obtain ⟨p, hp, rfl⟩ := (mem_hermitianPart_polySpace_iff k).mp (mem_hermitianPart_iff.mpr hk)
    refine Submodule.sum_mem _ fun α _ ↦ mvPolyToCMap.range.mul_mem ?_
      (symmPolySubalg_le_mvPolyToCMap_range (hp α))
    rw [imagMonom_def]
    exact mvPolyToCMap.range.mul_mem (mvPolyToCMap.range.mul_mem
      (mvPolyToCMap.range.pow_mem ⟨MvPolynomial.X 1, mvPolyToCMap_X 1⟩ _)
      (mvPolyToCMap.range.pow_mem ⟨MvPolynomial.X 2, mvPolyToCMap_X 2⟩ _))
      (mvPolyToCMap.range.pow_mem ⟨MvPolynomial.X 3, mvPolyToCMap_X 3⟩ _)
  · rintro _ ⟨P, rfl⟩
    rw [mem_hermitianPart_iff, polySpaceWithTop_top]
    induction P using MvPolynomial.induction_on with
    | C r =>
      change toQuatCMap (mvPolyToCMap (MvPolynomial.C r)) ∈ fullPolySubalg.toSubalgebra
      rw [mvPolyToCMap_def, MvPolynomial.aeval_C, toQuatCMap.commutes r]
      exact fullPolySubalg.toSubalgebra.algebraMap_mem r
    | add p q hp hq =>
      change toQuatCMap (mvPolyToCMap (p + q)) ∈ fullPolySubalg.toSubalgebra
      rw [map_add, map_add]; exact fullPolySubalg.toSubalgebra.add_mem hp hq
    | mul_X p i hp =>
      change toQuatCMap (mvPolyToCMap (p * MvPolynomial.X i)) ∈ fullPolySubalg.toSubalgebra
      rw [map_mul, mvPolyToCMap_X, map_mul]
      refine fullPolySubalg.toSubalgebra.mul_mem hp (mem_iSup_polySpace_iff.mpr ⟨0, ?_⟩)
      rw [polySpace_zero, ← mem_hermitianPart_iff, mem_hermitianPart_basicPolySpace_iff]
      fin_cases i
      · exact ⟨coordCMap 0, coordCMap_zero_mem_symmPolySubalg, 0, symmPolySubalg.zero_mem, 0,
          symmPolySubalg.zero_mem, 0, symmPolySubalg.zero_mem, by simp⟩
      · exact ⟨0, symmPolySubalg.zero_mem, 1, symmPolySubalg.one_mem, 0,
          symmPolySubalg.zero_mem, 0, symmPolySubalg.zero_mem, by simp⟩
      · exact ⟨0, symmPolySubalg.zero_mem, 0, symmPolySubalg.zero_mem, 1,
          symmPolySubalg.one_mem, 0, symmPolySubalg.zero_mem, by simp⟩
      · exact ⟨0, symmPolySubalg.zero_mem, 0, symmPolySubalg.zero_mem, 0,
          symmPolySubalg.zero_mem, 1, symmPolySubalg.one_mem, by simp⟩

/-- Remark `\label{rem4.14}`:
`\mathbb{H}^\infty[q^*, q] = \mathbb{R}[x] + \mathbb{R}[x]\mathrm{i} + `
`\mathbb{R}[x]\mathrm{j} + \mathbb{R}[x]\mathrm{k}`. -/
theorem mem_fullPolySpace_iff {f : C(ℍ, ℍ)} :
    f ∈ polySpaceWithTop ⊤ ↔
      herPartZero f ∈ mvPolyToCMap.range ∧ herPartOne f ∈ mvPolyToCMap.range ∧
        herPartTwo f ∈ mvPolyToCMap.range ∧ herPartThree f ∈ mvPolyToCMap.range := by
  constructor
  · intro hf
    have hparts := herPart_mem_hermitianPart (isStarInvariant_polySpaceWithTop ⊤)
      (isTwoSidedHSubspace_polySpaceWithTop ⊤) hf
    rwa [hermitianPart_fullPolySpace] at hparts
  · rintro ⟨h0, h1, h2, h3⟩
    rw [← Subalgebra.mem_toSubmodule, ← hermitianPart_fullPolySpace] at h0 h1 h2 h3
    rw [eq_sum_herParts f]
    exact (polySpaceWithTop ⊤).add_mem ((polySpaceWithTop ⊤).add_mem
      ((polySpaceWithTop ⊤).add_mem (toQuatCMap_mem_of_mem_hermitianPart h0)
        ((isTwoSidedHSubspace_polySpaceWithTop ⊤).const_mul_mem qI
          (toQuatCMap_mem_of_mem_hermitianPart h1)))
      ((isTwoSidedHSubspace_polySpaceWithTop ⊤).const_mul_mem qJ
        (toQuatCMap_mem_of_mem_hermitianPart h2)))
      ((isTwoSidedHSubspace_polySpaceWithTop ⊤).const_mul_mem qK
        (toQuatCMap_mem_of_mem_hermitianPart h3))

end FullPolySpace

/-! ### 5. Adapted space property of `\mathbb{H}^k[q^*, q]_{\mathrm{her}}` -/

section AdaptedPolySpaces

private lemma abs_coordCMap_le (i : Fin 4) (q : ℍ) :
    |coordCMap i q| ≤ normSqCMap q + 1 := by
  have hsq : coordCMap i q ^ 2 ≤ normSqCMap q := by
    rw [normSqCMap_apply]
    fin_cases i <;>
    · simp only [Fin.isValue, Fin.reduceFinMk, coordCMap_zero_apply, coordCMap_one_apply,
        coordCMap_two_apply, coordCMap_three_apply]
      linarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
  nlinarith [sq_abs (coordCMap i q), sq_nonneg (|coordCMap i q| - 1), abs_nonneg (coordCMap i q)]

private lemma mvPolyToCMap_bound (P : MvPolynomial (Fin 4) ℝ) :
    ∃ (M : ℝ) (d : ℕ), 0 < M ∧ ∀ q : ℍ, |(mvPolyToCMap P) q| ≤ M * (normSqCMap q + 1) ^ d := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    refine ⟨|r| + 1, 0, by positivity, fun q ↦ ?_⟩
    rw [mvPolyToCMap_def, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    simp only [pow_zero, mul_one, Algebra.algebraMap_eq_smul_one, ContinuousMap.smul_apply,
      ContinuousMap.one_apply, smul_eq_mul]
    linarith
  | add p q ihp ihq =>
    rcases ihp with ⟨Mp, dp, hMp, hp⟩
    rcases ihq with ⟨Mq, dq, hMq, hq⟩
    refine ⟨Mp + Mq, max dp dq, by positivity, fun x ↦ ?_⟩
    have hge1 : 1 ≤ normSqCMap x + 1 := by
      have : 0 ≤ normSqCMap x := by rw [normSqCMap_eq_norm_sq]; positivity
      linarith
    calc |(mvPolyToCMap (p + q)) x|
        ≤ |(mvPolyToCMap p) x| + |(mvPolyToCMap q) x| := by
          rw [map_add, ContinuousMap.add_apply]; exact abs_add_le _ _
      _ ≤ Mp * (normSqCMap x + 1) ^ dp + Mq * (normSqCMap x + 1) ^ dq := add_le_add (hp x) (hq x)
      _ ≤ Mp * (normSqCMap x + 1) ^ max dp dq + Mq * (normSqCMap x + 1) ^ max dp dq :=
          add_le_add
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hge1 (le_max_left _ _)) hMp.le)
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hge1 (le_max_right _ _)) hMq.le)
      _ = (Mp + Mq) * (normSqCMap x + 1) ^ max dp dq := by ring
  | mul_X p i ihp =>
    rcases ihp with ⟨M, d, hM, hp⟩
    refine ⟨M, d + 1, hM, fun q ↦ ?_⟩
    rw [map_mul, mvPolyToCMap_X, ContinuousMap.mul_apply, abs_mul, pow_succ, ← mul_assoc]
    exact mul_le_mul (hp q) (abs_coordCMap_le i q) (abs_nonneg _)
      (by rw [normSqCMap_eq_norm_sq]; positivity)

private lemma symmPolySubalg_mul_mem_hermitianPart_polySpaceWithTop (k : ℕ∞) {f p : C(ℍ, ℝ)}
    (hf : f ∈ hermitianPart (polySpaceWithTop k)) (hp : p ∈ symmPolySubalg) :
    f * p ∈ hermitianPart (polySpaceWithTop k) := by
  cases k with
  | top =>
    rw [hermitianPart_fullPolySpace] at hf ⊢
    exact mvPolyToCMap.range.mul_mem hf (symmPolySubalg_le_mvPolyToCMap_range hp)
  | coe k => exact symmPolySubalg_mul_mem_hermitianPart_polySpace k hf hp

/-- Proposition `\label{adaptedH_L}`: for every `k ∈ ℕ∞` and closed subset `K ⊆ ℍ`,
the restriction `\mathbb{H}^k[q^*, q]_{\mathrm{her}}\lceil_K` is an adapted subspace of
`C(K, ℝ)`. -/
theorem isAdaptedSubspace_polySpaceWithTop (k : ℕ∞) {K : Set ℍ} (hK : IsClosed K) :
    IsAdaptedSubspace (hermitianPart (restrictQuatSubmodule K (polySpaceWithTop k))) := by
  rw [hermitianPart_restrictQuatSubmodule (isStarInvariant_polySpaceWithTop k),
    isAdaptedSubspace_iff]
  have hN_mem := normSqCMap_add_one_mem_hermitianPart k
  have hN_pow (d : ℕ) : (normSqCMap + 1) ^ d ∈ hermitianPart (polySpaceWithTop k) :=
    hermitianPart_mono (polySpaceWithTop_mono bot_le) (symmPolySubalg_mem_hermitianPart_polySpace 0
      (symmPolySubalg.pow_mem (symmPolySubalg.add_mem normSqCMap_mem_symmPolySubalg
        symmPolySubalg.one_mem) d))
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨P, hP⟩ := (hermitianPart_mono (polySpaceWithTop_mono le_top)).trans_eq
      hermitianPart_fullPolySpace hf
    have hPf : mvPolyToCMap P = f := hP
    obtain ⟨M, d, _, hbd⟩ := mvPolyToCMap_bound P
    have hg_mem := (hermitianPart (polySpaceWithTop k)).smul_mem M (hN_pow d)
    have hf1_mem := (hermitianPart (polySpaceWithTop k)).add_mem hf hg_mem
    refine ⟨⟨restrictRealMap K (f + M • (normSqCMap + 1) ^ d), Submodule.mem_map_of_mem hf1_mem⟩,
      mem_adaptedPosCone_iff.mpr fun x ↦ ?_,
      ⟨restrictRealMap K (M • (normSqCMap + 1) ^ d), Submodule.mem_map_of_mem hg_mem⟩,
      mem_adaptedPosCone_iff.mpr fun x ↦ ?_, by ext x; simp⟩
    · have hbdx := hbd x.1; rw [hPf] at hbdx
      simp only [restrictRealMap_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
        ContinuousMap.pow_apply, ContinuousMap.one_apply, smul_eq_mul]
      linarith [neg_le_of_abs_le hbdx]
    · have hbdx := hbd x.1; rw [hPf] at hbdx
      simp only [restrictRealMap_apply, ContinuousMap.smul_apply, ContinuousMap.pow_apply,
        ContinuousMap.add_apply, ContinuousMap.one_apply, smul_eq_mul]
      exact (abs_nonneg _).trans hbdx
  · intro x
    refine ⟨⟨restrictRealMap K (normSqCMap + 1), Submodule.mem_map_of_mem hN_mem⟩,
      mem_adaptedPosCone_iff.mpr fun y ↦ ?_, ?_⟩ <;>
    · simp only [restrictRealMap_apply, ContinuousMap.add_apply, ContinuousMap.one_apply]
      rw [normSqCMap_eq_norm_sq]; positivity
  · rintro ⟨_, ⟨f, hf, rfl⟩⟩ hf_nn
    have hf_nn' : ∀ x : K, 0 ≤ f x.1 := fun x ↦ by
      simpa [restrictRealMap_apply] using mem_adaptedPosCone_iff.mp hf_nn x
    have hprod_mem : f * (normSqCMap + 1) ∈ hermitianPart (polySpaceWithTop k) :=
      symmPolySubalg_mul_mem_hermitianPart_polySpaceWithTop k hf
        (symmPolySubalg.add_mem normSqCMap_mem_symmPolySubalg symmPolySubalg.one_mem)
    refine ⟨⟨restrictRealMap K (f * (normSqCMap + 1)), Submodule.mem_map_of_mem hprod_mem⟩,
      mem_adaptedPosCone_iff.mpr fun x ↦ ?_, fun ε hε ↦ ?_⟩
    · simp only [restrictRealMap_apply, ContinuousMap.mul_apply, ContinuousMap.add_apply,
        ContinuousMap.one_apply]
      exact mul_nonneg (hf_nn' x) (by rw [normSqCMap_eq_norm_sq]; positivity)
    · let R : ℝ := Real.sqrt (max 0 (ε⁻¹ - 1))
      refine ⟨Subtype.val ⁻¹' Metric.closedBall (0 : ℍ) R,
        hK.isClosedEmbedding_subtypeVal.isCompact_preimage
          (ProperSpace.isCompact_closedBall (0 : ℍ) R), fun x hx ↦ ?_⟩
      have hx_norm : R < ‖x.1‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hR_sq : ε⁻¹ - 1 ≤ R ^ 2 := by
        rw [Real.sq_sqrt (le_max_left _ _)]; exact le_max_right _ _
      have hx_sq : ε⁻¹ - 1 < ‖x.1‖ ^ 2 :=
        hR_sq.trans_lt (by nlinarith [Real.sqrt_nonneg (max 0 (ε⁻¹ - 1))])
      have h1_le : 1 ≤ ε * (normSqCMap x.1 + 1) := by
        rw [normSqCMap_eq_norm_sq]
        have heq : 1 = ε * ε⁻¹ := (mul_inv_cancel₀ hε.ne').symm
        nlinarith
      calc (restrictRealMap K f) x
          = f x.1 * 1 := by simp
        _ ≤ f x.1 * (ε * (normSqCMap x.1 + 1)) := mul_le_mul_of_nonneg_left h1_le (hf_nn' x)
        _ = ε * (restrictRealMap K (f * (normSqCMap + 1))) x := by
            simp [restrictRealMap_apply]; ring

end AdaptedPolySpaces

end Papers.arxiv_2608_00188

end
