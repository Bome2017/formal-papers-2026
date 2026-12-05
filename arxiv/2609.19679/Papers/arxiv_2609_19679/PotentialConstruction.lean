module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Y. Zhong, "Contact Large Deviations of
   Stochastic Vector Bundles", arXiv:2609.19679 (v1), https://arxiv.org/abs/2609.19679. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19679.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Calculus.Gradient

/-!
# Construction of Contact Potentials (Section 3 of `arXiv:2609.19679v1`)

Formalization of Section 3 of *Contact Large Deviations of Stochastic Vector Bundles* under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Covers the master equation,
Euler homogeneity, order-by-order consistency & `N = 2` closure, projected Lie transport &
degeneracy preservation (`prop:transport-deg`), zero-order construction (`prop:H0-construction`),
Duhamel formula (`eq:H2-solution`), and fluctuation budget bounds (`rmk:fluctuation-budget`).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_19679

open MeasureTheory Filter Topology Set Real InnerProductSpace
open scoped Gradient Interval Matrix

section Helpers

private lemma hasDeriv_fst {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {F : ℝ × P → Q} {t : ℝ} {x : P}
    (hF : DifferentiableAt ℝ F (t, x)) :
    HasDerivAt (fun s ↦ F (s, x)) (fderiv ℝ F (t, x) (1, 0)) t :=
  hF.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

private lemma hasFDerivAt_deriv_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × E → ℝ} {t : ℝ} {x : E} (hF : ContDiffAt ℝ 2 F (t, x)) :
    HasFDerivAt (fun z ↦ deriv (fun s ↦ F (s, z)) t)
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : E))).comp
        ((fderiv ℝ (fderiv ℝ F) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E))) x :=
  ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : E))).hasFDerivAt.comp x
    (((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt.comp x
      ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)))).congr_of_eventuallyEq
    ((((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually
      ((hF.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt (by simp))).mono
      fun _ hz ↦ (hasDeriv_fst hz).deriv)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma grad_add_at {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : gradient (fun u ↦ f u + g u) x = gradient f x + gradient g x :=
  by rw [gradient, gradient, gradient, (hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv, map_add]

private lemma grad_smul_at {c : ℝ} {f : E → ℝ} {x : E} (h : DifferentiableAt ℝ f x) :
    gradient (fun u ↦ c * f u) x = c • gradient f x := by
  rw [gradient, gradient, (h.hasFDerivAt.const_mul c).fderiv, map_smul]

private lemma grad_sum_at {κ : Type*} (s : Finset κ) {f : κ → E → ℝ} {x : E}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) :
    gradient (fun u ↦ ∑ k ∈ s, f k u) x = ∑ k ∈ s, gradient (f k) x := by
  rw [gradient, (HasFDerivAt.fun_sum fun k hk ↦ (hf k hk).hasFDerivAt).fderiv, map_sum]; rfl

private lemma grad_inner_const (w φ : E) : gradient (fun ψ ↦ ⟪w, ψ⟫_ℝ) φ = w :=
  (hasGradientAt_iff_hasFDerivAt.mpr <| (innerSL ℝ w).hasFDerivAt.congr_fderiv <|
    by ext u; simp).gradient

private lemma inner_grad_snd {F : ℝ × E → ℝ} {t : ℝ} {x : E} (hF : DifferentiableAt ℝ F (t, x))
    (u : E) : ⟪gradient (fun z ↦ F (t, z)) x, u⟫_ℝ = fderiv ℝ F (t, x) (0, u) := by
  rw [inner_gradient_left]
  exact congrArg (fun L : E →L[ℝ] ℝ ↦ L u)
    (hF.hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))).fderiv

private lemma hasDerivAt_curve {F : ℝ → E → ℝ} {γ : ℝ → E} {t : ℝ} {γ' : E}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (t, γ t)) (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (fun s ↦ F s (γ s))
      (deriv (fun s ↦ F s (γ t)) t + ⟪γ', gradient (F t) (γ t)⟫_ℝ) t := by
  refine (hF.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk hγ)).congr_deriv ?_
  rw [show ((1 : ℝ), γ') = ((1 : ℝ), (0 : E)) + ((0 : ℝ), γ') by ext <;> simp, map_add,
    ← (hasDeriv_fst hF).deriv, ← inner_grad_snd hF, real_inner_comm]; rfl

private lemma materialDeriv_const_mul {v : ℝ → E → E} {c : ℝ} {f : ℝ → E → ℝ} {t : ℝ} {y : E}
    (ht : DifferentiableAt ℝ (fun s ↦ f s y) t) (hy : DifferentiableAt ℝ (f t) y) :
    materialDeriv v (fun s z ↦ c * f s z) t y = c * materialDeriv v f t y := by
  rw [materialDeriv_apply, materialDeriv_apply, deriv_const_mul c ht, grad_smul_at hy,
    real_inner_smul_right]; ring

private lemma materialDeriv_sum {κ : Type*} (s : Finset κ) {v : ℝ → E → E}
    {f : κ → ℝ → E → ℝ} {t : ℝ} {y : E}
    (hft : ∀ k ∈ s, DifferentiableAt ℝ (fun τ ↦ f k τ y) t)
    (hfy : ∀ k ∈ s, DifferentiableAt ℝ (f k t) y) :
    materialDeriv v (fun τ z ↦ ∑ k ∈ s, f k τ z) t y = ∑ k ∈ s, materialDeriv v (f k) t y := by
  rw [materialDeriv_apply, deriv_fun_sum fun k hk ↦ hft k hk, grad_sum_at s fun k hk ↦ hfy k hk,
    inner_sum, ← Finset.sum_add_distrib]
  simp_rw [materialDeriv_apply]

private lemma materialDeriv_mul {v : ℝ → E → E} {f g : ℝ → E → ℝ} {t : ℝ} {y : E}
    (hft : DifferentiableAt ℝ (fun s ↦ f s y) t) (hgt : DifferentiableAt ℝ (fun s ↦ g s y) t)
    (hfy : DifferentiableAt ℝ (f t) y) (hgy : DifferentiableAt ℝ (g t) y) :
    materialDeriv v (fun s z ↦ f s z * g s z) t y =
      materialDeriv v f t y * g t y + f t y * materialDeriv v g t y := by
  have hg_prod : gradient (fun z ↦ f t z * g t z) y =
      g t y • gradient (f t) y + f t y • gradient (g t) y := by
    apply (toDual ℝ E).injective; ext u
    simp only [toDual_gradient, (hfy.hasFDerivAt.fun_mul hgy.hasFDerivAt).fderiv,
      map_add, map_smul, smul_eq_mul, add_apply, smul_apply]; ring
  rw [materialDeriv_apply, materialDeriv_apply, materialDeriv_apply, deriv_fun_mul hft hgt,
    hg_prod, inner_add_right, inner_smul_right, inner_smul_right]; ring

private lemma grad_coord_eq_fderiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (y : EuclideanSpace ℝ ι) (i : ι) :
    gradient f y i = fderiv ℝ f y (EuclideanSpace.single i 1) := by
  rw [← EuclideanSpace.basisFun_inner (𝕜 := ℝ) (ι := ι) (gradient f y) i,
    EuclideanSpace.basisFun_apply (𝕜 := ℝ) (ι := ι) i, real_inner_comm, inner_gradient_left]

end Helpers

/-! ### Master equation, Euler homogeneity, and order-based consistency -/

section MasterEquation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Antisymmetry and bilinearity over finite sums of `contactPoissonBracket`. -/
theorem contactPoissonBracket_antisymm_and_sum {κ : Type*} (s : Finset κ) (c : κ → ℝ)
    (F : κ → ℝ → E → E → ℝ) (G : ℝ → E → E → ℝ) (t : ℝ) (y φ : E) :
    (∀ A B : ℝ → E → E → ℝ, contactPoissonBracket A B t y φ = -contactPoissonBracket B A t y φ) ∧
      ((∀ k ∈ s, DifferentiableAt ℝ (fun z ↦ F k t z φ) y) →
        (∀ k ∈ s, DifferentiableAt ℝ (fun ψ ↦ F k t y ψ) φ) →
        contactPoissonBracket (fun s' z ψ ↦ ∑ k ∈ s, c k * F k s' z ψ) G t y φ =
          ∑ k ∈ s, c k * contactPoissonBracket (F k) G t y φ ∧
        contactPoissonBracket G (fun s' z ψ ↦ ∑ k ∈ s, c k * F k s' z ψ) t y φ =
          ∑ k ∈ s, c k * contactPoissonBracket G (F k) t y φ) := by
  have hant : ∀ A B : ℝ → E → E → ℝ,
      contactPoissonBracket A B t y φ = -contactPoissonBracket B A t y φ := fun A B ↦ by
    rw [contactPoissonBracket_def, contactPoissonBracket_def]; simp only [neg_sub, real_inner_comm]
  refine ⟨hant, fun hy hφ ↦ ?_⟩
  have hL : contactPoissonBracket (fun s' z ψ ↦ ∑ k ∈ s, c k * F k s' z ψ) G t y φ =
      ∑ k ∈ s, c k * contactPoissonBracket (F k) G t y φ := by
    rw [contactPoissonBracket_def, grad_sum_at s fun k hk ↦ (hy k hk).const_mul (c k),
      grad_sum_at s fun k hk ↦ (hφ k hk).const_mul (c k),
      Finset.sum_congr rfl fun k hk ↦ grad_smul_at (hy k hk),
      Finset.sum_congr rfl fun k hk ↦ grad_smul_at (hφ k hk), sum_inner, sum_inner,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [contactPoissonBracket_def, real_inner_smul_left, real_inner_smul_left]; ring
  refine ⟨hL, ?_⟩; rw [hant, hL, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hant (F k) G]; ring

/-- Commutativity of `eulerOp` and `constraintOp` with `∂_t` via Schwarz symmetry, and equivalence
between `∂_t ε + {ε, H}` and `D[∂_t H] + {D[H], H}` (`eq:master-equation`). -/
theorem masterEquation_eq_constraintEvolution {H : ℝ → E → E → ℝ} {t : ℝ} {y φ : E}
    (hH : ContDiffAt ℝ 2 (fun p : ℝ × E ↦ H p.1 y p.2) (t, φ)) :
    eulerOp (fun s z ψ ↦ deriv (fun s' ↦ H s' z ψ) s) t y φ =
        deriv (fun s ↦ eulerOp H s y φ) t ∧
      constraintOp (fun s z ψ ↦ deriv (fun s' ↦ H s' z ψ) s) t y φ =
        deriv (fun s ↦ constraintOp H s y φ) t ∧
      constraintOp (fun s z ψ ↦ deriv (fun s' ↦ H s' z ψ) s) t y φ +
          contactPoissonBracket (constraintOp H) H t y φ =
        deriv (fun s ↦ constraintOp H s y φ) t +
          contactPoissonBracket (constraintOp H) H t y φ := by
  let g : ℝ × E → ℝ := fun p ↦ H p.1 y p.2
  have hg := (hH.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt (by simp)
  have hs : HasDerivAt (fun s ↦ eulerOp H s y φ) (fderiv ℝ (fderiv ℝ g) (t, φ) (1, 0) (0, φ)) t :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), φ)).hasFDerivAt.comp_hasDerivAt t (hasDeriv_fst
      ((hH.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)))).congr_of_eventuallyEq
      ((((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually hg).mono
        fun s hs' ↦ by dsimp only [id_eq] at hs' ⊢; rw [eulerOp_def, real_inner_comm,
          inner_grad_snd hs']; rfl)
  have heu : eulerOp (fun s z ψ ↦ deriv (fun s' ↦ H s' z ψ) s) t y φ =
      deriv (fun s ↦ eulerOp H s y φ) t := by
    rw [eulerOp_def, real_inner_comm, inner_gradient_left, (hasFDerivAt_deriv_fst hH).fderiv,
      hs.deriv]
    simpa using ((hH.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, φ)).symm
  have hcon : constraintOp (fun s z ψ ↦ deriv (fun s' ↦ H s' z ψ) s) t y φ =
      deriv (fun s ↦ constraintOp H s y φ) t := by
    simp only [constraintOp_apply]; rw [heu, ← deriv_fun_sub hs.differentiableAt
      (hasDeriv_fst (hH.differentiableAt (by simp))).differentiableAt]
  exact ⟨heu, hcon, by rw [hcon]⟩

private lemma inner_grad_phase {H : ℝ → E → E → ℝ} {t : ℝ} {y φ : E}
    (hH : DifferentiableAt ℝ (fun q : ℝ × E × E ↦ H q.1 q.2.1 q.2.2) (t, y, φ)) (u : E) :
    ⟪gradient (fun z ↦ H t z φ) y, u⟫_ℝ =
        fderiv ℝ (fun q : ℝ × E × E ↦ H q.1 q.2.1 q.2.2) (t, y, φ) (0, u, 0) ∧
      ⟪gradient (fun ψ ↦ H t y ψ) φ, u⟫_ℝ =
        fderiv ℝ (fun q : ℝ × E × E ↦ H q.1 q.2.1 q.2.2) (t, y, φ) (0, 0, u) := by
  refine ⟨?_, ?_⟩ <;> rw [inner_gradient_left]
  · have hc : HasFDerivAt (fun z : E ↦ (t, z, φ)) ((0 : E →L[ℝ] ℝ).prod
        ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] E))) y :=
      (hasFDerivAt_const t y).prodMk ((hasFDerivAt_id y).prodMk (hasFDerivAt_const φ y))
    exact congrArg (fun L : E →L[ℝ] ℝ ↦ L u) (hH.hasFDerivAt.comp y hc).fderiv
  · have hc : HasFDerivAt (fun ψ : E ↦ (t, y, ψ)) ((0 : E →L[ℝ] ℝ).prod
        ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E))) φ :=
      (hasFDerivAt_const t φ).prodMk ((hasFDerivAt_const y φ).prodMk (hasFDerivAt_id φ))
    exact congrArg (fun L : E →L[ℝ] ℝ ↦ L u) (hH.hasFDerivAt.comp φ hc).fderiv

/-- Total derivative of `ε = D[H]` along a contact flow equals `D[∂_t H] + {D[H], H}`
(`eq:epsilon_evolution`, `eq:master-equation`). -/
theorem constraintOp_deriv_along_contact {H : ℝ → E → E → ℝ} {γ ψ : ℝ → E} {t : ℝ}
    (hH : ContDiffAt ℝ 2 (fun q : ℝ × E × E ↦ H q.1 q.2.1 q.2.2) (t, γ t, ψ t))
    (hγ : HasDerivAt γ (gradient (fun w ↦ H t (γ t) w) (ψ t)) t)
    (hψ : HasDerivAt ψ (-gradient (fun z ↦ H t z (ψ t)) (γ t)) t) :
    HasDerivAt (fun s ↦ constraintOp H s (γ s) (ψ s))
      (constraintOp (fun s z w ↦ deriv (fun s' ↦ H s' z w) s) t (γ t) (ψ t) +
        contactPoissonBracket (constraintOp H) H t (γ t) (ψ t)) t := by
  let g : ℝ × E × E → ℝ := fun q ↦ H q.1 q.2.1 q.2.2
  let ε : ℝ × E × E → ℝ := fun q ↦ constraintOp H q.1 q.2.1 q.2.2
  have hε : DifferentiableAt ℝ ε (t, γ t, ψ t) :=
    ((((ContinuousLinearMap.id ℝ (ℝ × E × E →L[ℝ] ℝ)).isBoundedBilinearMap.differentiableAt
        _).comp (t, γ t, ψ t) (((hH.fderiv_right (m := 1) (by norm_num)).differentiableAt
          (by simp)).prodMk ((differentiableAt_const (0 : ℝ)).prodMk
          ((differentiableAt_const (0 : E)).prodMk
            (differentiableAt_snd.comp _ differentiableAt_snd))))
      |>.sub (hH.differentiableAt (by simp))).congr_of_eventuallyEq <|
      ((hH.eventually (by simp)).mono fun _ hq ↦ hq.differentiableAt (by simp)).mono
        fun q hq ↦ by
          dsimp only [ε]; rw [constraintOp_def, real_inner_comm, (inner_grad_phase hq q.2.2).2]
          rfl)
  have hdt' : HasDerivAt (fun s ↦ constraintOp H s (γ t) (ψ t))
      (fderiv ℝ ε (t, γ t, ψ t) (1, 0, 0)) t :=
    (hε.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk
      ((hasDerivAt_const t (γ t)).prodMk (hasDerivAt_const t (ψ t))))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  refine ((hε.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk
    (hγ.prodMk hψ))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [show ((1 : ℝ), gradient (fun w ↦ H t (γ t) w) (ψ t), -gradient (fun z ↦ H t z (ψ t)) (γ t)) =
      ((1 : ℝ), (0 : E), (0 : E)) + ((0 : ℝ), gradient (fun w ↦ H t (γ t) w) (ψ t), (0 : E)) -
        ((0 : ℝ), (0 : E), gradient (fun z ↦ H t z (ψ t)) (γ t)) by ext <;> simp,
    map_sub, map_add, ← hdt'.deriv, ← (inner_grad_phase (H := constraintOp H) hε _).1,
    ← (inner_grad_phase (H := constraintOp H) hε _).2, add_sub_assoc,
    ← contactPoissonBracket_def (constraintOp H) H t (γ t) (ψ t),
    ← (masterEquation_eq_constraintEvolution (hH.comp (t, ψ t)
      (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd)))).2.1]

/-- **Euler's homogeneous function theorem** (`eq:epsilon-expansion`) and `constraintOp` on
truncated potentials. -/
theorem eulerOp_and_constraintOp_truncated {N : ℕ} {Hseq : ℕ → ℝ → E → E → ℝ} {t : ℝ} {y φ : E} :
    (∀ {k : ℕ} {Hk : ℝ → E → E → ℝ}, IsPhiHomogeneous k Hk →
      DifferentiableAt ℝ (fun ψ ↦ Hk t y ψ) φ →
      eulerOp Hk t y φ = (k : ℝ) * Hk t y φ ∧
        constraintOp Hk t y φ = ((k : ℝ) - 1) * Hk t y φ) ∧
      ((∀ k ≤ N, IsPhiHomogeneous k (Hseq k)) →
        (∀ k ≤ N, DifferentiableAt ℝ (fun ψ ↦ Hseq k t y ψ) φ) →
        constraintOp (truncatedPotential N Hseq) t y φ =
          ∑ k ∈ Finset.range (N + 1), ((k : ℝ) - 1) * Hseq k t y φ) := by
  have heul : ∀ {k : ℕ} {Hk : ℝ → E → E → ℝ}, IsPhiHomogeneous k Hk →
      DifferentiableAt ℝ (fun ψ ↦ Hk t y ψ) φ →
      eulerOp Hk t y φ = (k : ℝ) * Hk t y φ ∧
        constraintOp Hk t y φ = ((k : ℝ) - 1) * Hk t y φ := fun {k} {Hk} hhom hdiff ↦ by
    have h2 : HasDerivAt (fun c : ℝ ↦ Hk t y (c • φ))
        (fderiv ℝ (fun ψ ↦ Hk t y ψ) ((1 : ℝ) • φ) φ) 1 :=
      (by simpa only [one_smul] using hdiff : DifferentiableAt ℝ (fun ψ ↦ Hk t y ψ)
        ((1 : ℝ) • φ)).hasFDerivAt.comp_hasDerivAt 1
        (by simpa using (hasDerivAt_id' (1 : ℝ)).smul_const φ)
    have heq := ((funext fun c ↦ (isPhiHomogeneous_iff.mp hhom) t y c φ) ▸ h2).unique
      ((hasDerivAt_pow k (1 : ℝ)).mul_const (Hk t y φ))
    simp only [one_smul, one_pow, mul_one] at heq
    have heu : eulerOp Hk t y φ = (k : ℝ) * Hk t y φ := by
      rw [eulerOp_def, real_inner_comm, inner_gradient_left, heq]
    exact ⟨heu, by rw [constraintOp_apply, heu]; ring⟩
  refine ⟨heul, fun hhom hdiff ↦ ?_⟩
  rw [constraintOp_def, show (fun ψ ↦ truncatedPotential N Hseq t y ψ) = fun ψ ↦
      ∑ k ∈ Finset.range (N + 1), Hseq k t y ψ from funext fun ψ ↦ truncatedPotential_def ..,
    grad_sum_at _ fun k hk ↦ hdiff k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
    inner_sum, truncatedPotential_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [← eulerOp_def, (heul (hhom k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
      (hdiff k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))).1]; ring

/-- Order-by-order consistency decomposition of the master equation (`eq:order-consistency`). -/
theorem masterEquation_truncatedPotential_eq_sum_consistencyTerm
    {N : ℕ} {Hseq : ℕ → ℝ → E → E → ℝ} {t : ℝ} {y φ : E}
    (hhom : ∀ k ≤ N, IsPhiHomogeneous k (Hseq k))
    (hC2 : ∀ k ≤ N, ContDiff ℝ 2 (fun q : ℝ × E × E ↦ Hseq k q.1 q.2.1 q.2.2)) :
    constraintOp (fun s z ψ ↦ deriv (fun s' ↦ truncatedPotential N Hseq s' z ψ) s) t y φ +
        contactPoissonBracket (constraintOp (truncatedPotential N Hseq))
          (truncatedPotential N Hseq) t y φ =
      ∑ p ∈ Finset.range (2 * N + 1),
        consistencyTerm (fun k ↦ if k ≤ N then Hseq k else 0) p t y φ := by
  let Htrunc : ℕ → ℝ → E → E → ℝ := fun k ↦ if k ≤ N then Hseq k else 0
  have hd : ∀ k ≤ N, Differentiable ℝ (fun q : ℝ × E × E ↦ Hseq k q.1 q.2.1 q.2.2) :=
    fun k hk ↦ (hC2 k hk).differentiable (by simp)
  have hds : ∀ k ≤ N, ∀ s z ψ, DifferentiableAt ℝ (fun s' ↦ Hseq k s' z ψ) s := fun k hk s z ψ ↦
    (hd k hk).comp (differentiable_id.prodMk (differentiable_const (z, ψ))) s
  have hdy : ∀ k ≤ N, ∀ s z ψ, DifferentiableAt ℝ (fun z' ↦ Hseq k s z' ψ) z := fun k hk s z ψ ↦
    (hd k hk).comp ((differentiable_const s).prodMk
      (differentiable_id.prodMk (differentiable_const ψ))) z
  have hdφ : ∀ k ≤ N, ∀ s z ψ, DifferentiableAt ℝ (fun ψ' ↦ Hseq k s z ψ') ψ := fun k hk s z ψ ↦
    (hd k hk).comp ((differentiable_const s).prodMk
      ((differentiable_const z).prodMk differentiable_id)) ψ
  have hC2_sum : ContDiffAt ℝ 2 (fun p : ℝ × E ↦ truncatedPotential N Hseq p.1 y p.2) (t, φ) := by
    rw [show (fun p : ℝ × E ↦ truncatedPotential N Hseq p.1 y p.2) =
        fun p : ℝ × E ↦ ∑ k ∈ Finset.range (N + 1), Hseq k p.1 y p.2 from
      funext fun p ↦ truncatedPotential_def ..]
    exact ContDiffAt.sum fun k hk ↦ (hC2 k (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp hk))).contDiffAt.comp (t, φ)
      (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))
  have hcon : (fun s z ψ ↦ constraintOp (truncatedPotential N Hseq) s z ψ) =
      fun s z ψ ↦ ∑ k ∈ Finset.range (N + 1), ((k : ℝ) - 1) * Hseq k s z ψ :=
    funext fun s ↦ funext fun z ↦ funext fun ψ ↦
      (eulerOp_and_constraintOp_truncated (N := N) (Hseq := Hseq) (t := s) (y := z) (φ := ψ)).2
        hhom fun k hk ↦ hdφ k hk s z ψ
  have hpb : contactPoissonBracket (constraintOp (truncatedPotential N Hseq))
      (truncatedPotential N Hseq) t y φ = ∑ k ∈ Finset.range (N + 1),
        ∑ m ∈ Finset.range (N + 1),
          ((k : ℝ) - 1) * contactPoissonBracket (Hseq k) (Hseq m) t y φ := by
    have htr : ∀ a b c, truncatedPotential N Hseq a b c =
        ∑ m ∈ Finset.range (N + 1), Hseq m a b c := fun _ _ _ ↦ truncatedPotential_def ..
    rw [show contactPoissonBracket (constraintOp (truncatedPotential N Hseq))
          (truncatedPotential N Hseq) t y φ =
        contactPoissonBracket (fun s z ψ ↦ ∑ k ∈ Finset.range (N + 1), ((k : ℝ) - 1) * Hseq k s z ψ)
          (fun s z ψ ↦ ∑ m ∈ Finset.range (N + 1), Hseq m s z ψ) t y φ by
      simp only [contactPoissonBracket_def, hcon, htr],
      ((contactPoissonBracket_antisymm_and_sum (Finset.range (N + 1)) (fun k : ℕ ↦ (k : ℝ) - 1)
        Hseq (fun s z ψ ↦ ∑ m ∈ Finset.range (N + 1), Hseq m s z ψ) t y φ).2
        (fun k hk ↦ hdy k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) t y φ)
        (fun k hk ↦ hdφ k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) t y φ)).1]
    exact Finset.sum_congr rfl fun k _ ↦ by
      have h2 := ((contactPoissonBracket_antisymm_and_sum (Finset.range (N + 1)) (fun _ ↦ (1 : ℝ))
        Hseq (Hseq k) t y φ).2
          (fun m hm ↦ hdy m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) t y φ)
          (fun m hm ↦ hdφ m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) t y φ)).2
      simp only [one_mul] at h2; rw [h2, Finset.mul_sum]
  have hdt : deriv (fun s ↦ constraintOp (truncatedPotential N Hseq) s y φ) t =
      ∑ p ∈ Finset.range (2 * N + 1), ((p : ℝ) - 1) * deriv (fun s ↦ Htrunc p s y φ) t := by
    rw [show (fun s ↦ constraintOp (truncatedPotential N Hseq) s y φ) = fun s ↦
        ∑ p ∈ Finset.range (N + 1), ((p : ℝ) - 1) * Hseq p s y φ from
      funext fun s ↦ congrFun (congrFun (congrFun hcon s) y) φ, deriv_fun_sum fun p hp ↦
        (hds p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)) t y φ).const_mul _]
    refine Eq.trans (Finset.sum_congr rfl fun p hp ↦ ?_) (Finset.sum_subset
      (Finset.range_mono (by omega)) fun p _ hp ↦ by
        have hnp : ¬ p ≤ N := fun h ↦ hp (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
        simp [Htrunc, hnp])
    have hpN := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    rw [deriv_const_mul _ (hds p hpN t y φ)]; simp [Htrunc, hpN]
  have hsum_pb : ∑ p ∈ Finset.range (2 * N + 1), consistencyBracketTerm Htrunc p t y φ =
      ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
        ((n : ℝ) - 1) * contactPoissonBracket (Hseq n) (Hseq m) t y φ := by
    let f : ℕ × ℕ → ℝ := fun p ↦
      ((p.1 : ℝ) - 1) * contactPoissonBracket (Hseq p.1) (Hseq p.2) t y φ
    have hpb' : ∀ n m : ℕ, ((n : ℝ) - 1) * contactPoissonBracket (Htrunc n) (Htrunc m) t y φ =
        if n ≤ N ∧ m ≤ N then f (n, m) else 0 := fun n m ↦ by
      by_cases hn : n ≤ N <;> by_cases hm : m ≤ N <;>
        simp [Htrunc, f, hn, hm, contactPoissonBracket_def]
    rw [show (∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
          ((n : ℝ) - 1) * contactPoissonBracket (Hseq n) (Hseq m) t y φ) =
        ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), f p from
      (Finset.sum_product (Finset.range (N + 1)) (Finset.range (N + 1)) f).symm]
    simp_rw [consistencyBracketTerm_def, hpb', Finset.sum_sigma']
    refine Finset.sum_bij_ne_zero (fun x _ _ ↦ (x.snd, x.fst + 1 - x.snd))
      (fun x _ hne ↦ by
        split_ifs at hne with hnm
        · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hnm.1),
            Finset.mem_range.mpr (Nat.lt_succ_of_le hnm.2)⟩
        · exact absurd rfl hne)
      (fun x₁ hx₁ _ x₂ hx₂ _ heq ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at hx₁ hx₂
        exact Sigma.ext (by have := congrArg Prod.fst heq; have := congrArg Prod.snd heq; omega)
          (heq_of_eq (congrArg Prod.fst heq)))
      (fun ⟨n, m⟩ hnm hne ↦ by
        simp only [Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] at hnm
        by_cases h0 : n = 0 ∧ m = 0
        · exact absurd (by simp [f, h0.1, h0.2, contactPoissonBracket_self]) hne
        · refine ⟨⟨n + m - 1, n⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega,
            fun h ↦ by
              simp only [ite_eq_right_iff] at h
              exact hne
                (by simpa [show n + m - 1 + 1 - n = m by omega] using h ⟨hnm.1, by omega⟩),
            by simp [show n + m - 1 + 1 - n = m by omega]⟩)
      (fun x _ hne ↦ by split_ifs at hne with hnm <;> [simp [hnm]; exact absurd rfl hne])
  rw [(masterEquation_eq_constraintEvolution hC2_sum).2.1, hdt, hpb, ← hsum_pb,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ (consistencyTerm_def ..).symm

/-- Low-order (`p = 0, 1, 2`) and high-order recurrence & `N = 2` closure (`eq:transport-zeroth`,
`eq:C_1`, `eq:second-order-consistency`, `eq:general-recurrence`, `subsec:truncation`). -/
theorem consistencyTerm_orders_and_closure (Hseq : ℕ → ℝ → E → E → ℝ) (N : ℕ) (t : ℝ)
    (y φ : E) :
    (consistencyTerm Hseq 0 t y φ =
        -(deriv (fun s ↦ Hseq 0 s y φ) t + contactPoissonBracket (Hseq 0) (Hseq 1) t y φ) ∧
      consistencyTerm Hseq 1 t y φ = -2 * contactPoissonBracket (Hseq 0) (Hseq 2) t y φ ∧
      consistencyTerm Hseq 2 t y φ = deriv (fun s ↦ Hseq 2 s y φ) t +
        contactPoissonBracket (Hseq 2) (Hseq 1) t y φ -
          3 * contactPoissonBracket (Hseq 0) (Hseq 3) t y φ) ∧
      (∀ {p : ℕ}, 3 ≤ p → consistencyTerm Hseq p t y φ =
        ((p : ℝ) - 1) * deriv (fun s ↦ Hseq p s y φ) t +
          ((p : ℝ) - 1) * contactPoissonBracket (Hseq p) (Hseq 1) t y φ +
          (∑ n ∈ Finset.Ico 2 p,
            ((n : ℝ) - 1) * contactPoissonBracket (Hseq n) (Hseq (p + 1 - n)) t y φ) -
          ((p : ℝ) + 1) * contactPoissonBracket (Hseq 0) (Hseq (p + 1)) t y φ) ∧
      (∀ {p : ℕ}, N + 1 ≤ p → consistencyTerm (fun k ↦ if k ≤ N then Hseq k else 0) p t y φ =
        ∑ k ∈ Finset.Icc (p + 1 - N) N,
          ((k : ℝ) - 1) * contactPoissonBracket (Hseq k) (Hseq (p + 1 - k)) t y φ) ∧
      (∀ {p : ℕ}, 3 ≤ p → consistencyTerm (fun k ↦ if k ≤ 2 then Hseq k else 0) p t y φ = 0) := by
  have hant := (contactPoissonBracket_antisymm_and_sum (∅ : Finset ℕ) (fun _ ↦ (0 : ℝ))
    (fun _ ↦ Hseq 0) (Hseq 0) t y φ).1
  have hcl : ∀ M {p : ℕ}, M + 1 ≤ p →
      consistencyTerm (fun k ↦ if k ≤ M then Hseq k else 0) p t y φ =
        ∑ k ∈ Finset.Icc (p + 1 - M) M,
          ((k : ℝ) - 1) * contactPoissonBracket (Hseq k) (Hseq (p + 1 - k)) t y φ :=
    fun M {p} hp ↦ by
      let Htrunc : ℕ → ℝ → E → E → ℝ := fun k ↦ if k ≤ M then Hseq k else 0
      have hd0 : deriv (fun s ↦ Htrunc p s y φ) t = 0 := by simp [Htrunc, show ¬ p ≤ M by omega]
      have hsub : Finset.Icc (p + 1 - M) M ⊆ Finset.range (p + 2) := fun k hk ↦ by
        rw [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega)
      have hzero : ∀ k ∈ Finset.range (p + 2), k ∉ Finset.Icc (p + 1 - M) M →
          ((k : ℝ) - 1) * contactPoissonBracket (Htrunc k) (Htrunc (p + 1 - k)) t y φ = 0 := by
        intro k _ hk; rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
        rcases hk with h | h
        · simp [Htrunc, show ¬ (p + 1 - k ≤ M) by omega, contactPoissonBracket_def]
        · simp [Htrunc, show ¬ (k ≤ M) by omega, contactPoissonBracket_def]
      rw [consistencyTerm_def, hd0, mul_zero, zero_add, consistencyBracketTerm_def,
        ← Finset.sum_subset hsub hzero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk; simp [Htrunc, hk.2, show p + 1 - k ≤ M by omega]
  refine ⟨⟨?_, ?_, ?_⟩, fun {p} hp ↦ ?_, fun {p} hp ↦ hcl N hp, fun {p} hp ↦ ?_⟩
  · simp [consistencyTerm_def, consistencyBracketTerm_def, Finset.sum_range_succ]; ring
  · simp [consistencyTerm_def, consistencyBracketTerm_def, Finset.sum_range_succ,
      hant (Hseq 2) (Hseq 0)]; ring
  · simp [consistencyTerm_def, consistencyBracketTerm_def, Finset.sum_range_succ,
      hant (Hseq 3) (Hseq 0)]; ring
  · rw [consistencyTerm_def, consistencyBracketTerm_def, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (show (0 : ℕ) ≤ 2 by omega) (show (2 : ℕ) ≤ p by omega),
      show Finset.Ico (0 : ℕ) 2 = {0, 1} by decide, Finset.sum_pair (by omega)]
    simp [show p + 1 - p = 1 by omega, hant (Hseq (p + 1)) (Hseq 0)]; ring
  · rw [hcl 2 hp]; rcases eq_or_lt_of_le hp with rfl | hp4
    · simp [contactPoissonBracket_self]
    · rw [show Finset.Icc (p + 1 - 2) 2 = ∅ by ext k; simp; omega, Finset.sum_empty]

end MasterEquation

/-! ### Transport, degeneracy, and projected Lie transport (`prop:transport-deg`) -/

section TransportAndDegeneracy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inner_mat_self (B : Matrix ι ι ℝ) (φ : EuclideanSpace ℝ ι) :
    ⟪φ, B.toEuclideanLin φ⟫_ℝ = ∑ i : ι, ∑ j : ι, φ i * φ j * B i j := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma inner_lin_transpose (B : Matrix ι ι ℝ) (u w : EuclideanSpace ℝ ι) :
    ⟪u, B.toEuclideanLin w⟫_ℝ = ⟪Bᵀ.toEuclideanLin u, w⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma inner_lin_symm {B : Matrix ι ι ℝ} (hB : B.IsSymm) (u w : EuclideanSpace ℝ ι) :
    ⟪u, B.toEuclideanLin w⟫_ℝ = ⟪w, B.toEuclideanLin u⟫_ℝ := by
  rw [inner_lin_transpose, hB.eq, real_inner_comm]

private lemma eq_zero_of_symm_quad {S : Matrix ι ι ℝ} (hS : S.IsSymm)
    (hq : ∀ φ : EuclideanSpace ℝ ι, ⟪φ, S.toEuclideanLin φ⟫_ℝ = 0) : S = 0 := by
  have hp : ∀ u w, ⟪u, S.toEuclideanLin w⟫_ℝ = 0 := fun u w ↦ by
    have h1 := hq (u + w)
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hq u, hq w,
      inner_lin_symm hS w u] at h1; linarith
  ext i j; simpa [EuclideanSpace.inner_single_left, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct] using hp (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

private lemma fderiv_eq_jac_lin {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {t : ℝ}
    {y : EuclideanSpace ℝ ι} (h : EuclideanSpace ℝ ι) :
    fderiv ℝ (v t) y h = (driftJacobian v t y).toEuclideanLin h := by
  nth_rw 1 [(by simpa [EuclideanSpace.basisFun_apply (𝕜 := ℝ) (ι := ι),
      EuclideanSpace.basisFun_repr] using ((EuclideanSpace.basisFun ι ℝ).sum_repr h).symm :
    h = ∑ j : ι, h j • EuclideanSpace.single j 1)]
  rw [map_sum]; ext i; simp only [WithLp.ofLp_sum, Finset.sum_apply, map_smul, PiLp.smul_apply,
    smul_eq_mul, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, driftJacobian_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm (h.ofLp j) _

/-- Spatial gradient of `z ↦ ⟨v t z, φ⟩` (`Mᵀ φ`) and fibre gradient of `(1/2)⟨ψ, B ψ⟩` (`B φ`). -/
theorem gradient_drift_and_quadForm {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {t : ℝ}
    {y : EuclideanSpace ℝ ι} (hv : DifferentiableAt ℝ (v t) y) {B : Matrix ι ι ℝ}
    (hB : B.IsSymm) (φ : EuclideanSpace ℝ ι) :
    gradient (fun z ↦ ⟪v t z, φ⟫_ℝ) y = (driftJacobian v t y)ᵀ.toEuclideanLin φ ∧
      gradient (fun ψ ↦ (1 / 2 : ℝ) * ⟪ψ, B.toEuclideanLin ψ⟫_ℝ) φ = B.toEuclideanLin φ := by
  refine ⟨HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_),
    HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)⟩
  · refine (((innerSL ℝ φ).hasFDerivAt.comp y hv.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp [real_inner_comm])).congr_fderiv ?_
    ext h; simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, toDual_apply_apply,
      fderiv_eq_jac_lin]; exact inner_lin_transpose _ _ _
  · refine ((hasFDerivAt_id φ).inner ℝ ((Matrix.toEuclideanCLM (𝕜 := ℝ)
      B).hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun ψ ↦
        (Matrix.toEuclideanCLM_apply (𝕜 := ℝ) B ψ).symm))).const_smul (1 / 2 : ℝ) |>.congr_fderiv ?_
    ext h; simp only [smul_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, id_eq,
      Matrix.toEuclideanCLM_apply, smul_eq_mul, toDual_apply_apply]
    rw [inner_lin_symm hB φ h, real_inner_comm h (B.toEuclideanLin φ)]; ring

/-- Homogeneous expansion and low-order (`p = 0, 1`) consistency terms of `quadContactPotential`
(`def:H-expansion`, `eq:transport-zeroth`, `eq:degeneracy-first`). -/
theorem quadContactPotential_expansion_and_lowOrders (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ) {t : ℝ} {y : EuclideanSpace ℝ ι}
    (hAsym : (A t y).IsSymm) (φ : EuclideanSpace ℝ ι) :
    let Hq := fun k s z ψ ↦ match k with
      | 0 => H₀ s z | 1 => ⟪v s z, ψ⟫_ℝ
      | 2 => (1 / 2 : ℝ) * ⟪ψ, (A s z).toEuclideanLin ψ⟫_ℝ | _ + 3 => 0
    (IsPhiHomogeneous 0 (Hq 0) ∧ IsPhiHomogeneous 1 (Hq 1) ∧ IsPhiHomogeneous 2 (Hq 2) ∧
      quadContactPotential H₀ v A = truncatedPotential 2 Hq) ∧
      (consistencyTerm Hq 0 t y φ = -materialDeriv v H₀ t y ∧
        consistencyTerm Hq 1 t y φ = -2 * ⟪φ, (A t y).toEuclideanLin (gradient (H₀ t) y)⟫_ℝ ∧
        ((∀ ψ, consistencyTerm Hq 1 t y ψ = 0) ↔
          (A t y).toEuclideanLin (gradient (H₀ t) y) = 0)) := by
  intro Hq
  have h1 : ∀ ψ, consistencyTerm Hq 1 t y ψ =
      -2 * ⟪ψ, (A t y).toEuclideanLin (gradient (H₀ t) y)⟫_ℝ := fun ψ ↦ by
    rw [(consistencyTerm_orders_and_closure Hq 2 t y ψ).1.2.1, contactPoissonBracket_def,
      (gradient_drift_and_quadForm (v := fun _ _ ↦ 0) (t := t) (y := y)
        (differentiableAt_const (0 : EuclideanSpace ℝ ι)) hAsym ψ).2,
      show gradient (fun _ : EuclideanSpace ℝ ι ↦ H₀ t y) ψ = 0 by simp [gradient],
      inner_zero_left, sub_zero, inner_lin_symm hAsym, real_inner_comm]
  refine ⟨⟨?_, ?_, ?_, funext fun s ↦ funext fun z ↦ funext fun ψ ↦ ?_⟩, ⟨?_, h1 φ, ?_⟩⟩
  · rw [isPhiHomogeneous_iff]; intro _ _ _ _; simp [Hq]
  · rw [isPhiHomogeneous_iff]; intro _ _ _ _; simp [Hq, real_inner_smul_right]
  · rw [isPhiHomogeneous_iff]; intro _ _ _ _
    simp only [Hq, map_smul, real_inner_smul_left, real_inner_smul_right]; ring
  · rw [quadContactPotential_apply, truncatedPotential_def, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring
  · rw [(consistencyTerm_orders_and_closure Hq 2 t y φ).1.1, contactPoissonBracket_def,
      materialDeriv_apply, show gradient (fun _ : EuclideanSpace ℝ ι ↦ H₀ t y) φ = 0 by
        simp [gradient], grad_inner_const, inner_zero_left, sub_zero, real_inner_comm]
  · simp_rw [h1, mul_eq_zero, show (-2 : ℝ) ≠ 0 by norm_num, false_or]
    exact ⟨fun h ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      simpa [real_inner_self_eq_norm_sq] using h ((A t y).toEuclideanLin (gradient (H₀ t) y)))),
      fun h ψ ↦ by rw [h, inner_zero_right]⟩

/-- **Step 1 of `prop:transport-deg`**: `∂_t H^(2) + {H^(2), H^(1)} = 0` iff standard Lie
transport `DA/Dt = M A + A Mᵀ` holds (`eq:standard-lie`). -/
theorem secondOrder_consistency_iff_standardLie
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    {t : ℝ} {y : EuclideanSpace ℝ ι} (hAt : ∀ i j, DifferentiableAt ℝ (fun s ↦ A s y i j) t)
    (hAy : ∀ i j, DifferentiableAt ℝ (fun z ↦ A t z i j) y)
    (hvy : DifferentiableAt ℝ (v t) y) (hAsym : ∀ s z, (A s z).IsSymm) :
    (∀ φ, deriv (fun s ↦ (1 / 2 : ℝ) * ⟪φ, (A s y).toEuclideanLin φ⟫_ℝ) t +
        contactPoissonBracket (fun s z ψ ↦ (1 / 2 : ℝ) * ⟪ψ, (A s z).toEuclideanLin ψ⟫_ℝ)
          (fun s z ψ ↦ ⟪v s z, ψ⟫_ℝ) t y φ = 0) ↔
      matrixMaterialDeriv v A t y =
        driftJacobian v t y * A t y + A t y * (driftJacobian v t y)ᵀ := by
  have hquad : ∀ φ : EuclideanSpace ℝ ι,
      deriv (fun s ↦ (1 / 2 : ℝ) * ⟪φ, (A s y).toEuclideanLin φ⟫_ℝ) t +
        contactPoissonBracket (fun s z ψ ↦ (1 / 2 : ℝ) * ⟪ψ, (A s z).toEuclideanLin ψ⟫_ℝ)
          (fun s z ψ ↦ ⟪v s z, ψ⟫_ℝ) t y φ =
      (1 / 2 : ℝ) * ⟪φ, (matrixMaterialDeriv v A t y -
        (driftJacobian v t y * A t y + A t y * (driftJacobian v t y)ᵀ)).toEuclideanLin φ⟫_ℝ := by
    intro φ
    have hmat : deriv (fun s ↦ (1 / 2 : ℝ) * ⟪φ, (A s y).toEuclideanLin φ⟫_ℝ) t +
        ⟪gradient (fun z ↦ (1 / 2 : ℝ) * ⟪φ, (A t z).toEuclideanLin φ⟫_ℝ) y,
          gradient (fun ψ ↦ ⟪v t y, ψ⟫_ℝ) φ⟫_ℝ =
        (1 / 2 : ℝ) * ⟪φ, (matrixMaterialDeriv v A t y).toEuclideanLin φ⟫_ℝ := by
      rw [grad_inner_const]
      have hcomm :
          ⟪gradient (fun z ↦ (1 / 2 : ℝ) * ⟪φ, (A t z).toEuclideanLin φ⟫_ℝ) y, v t y⟫_ℝ =
            ⟪v t y, gradient (fun z ↦ (1 / 2 : ℝ) * ⟪φ, (A t z).toEuclideanLin φ⟫_ℝ) y⟫_ℝ :=
        real_inner_comm _ _
      rw [hcomm]
      simp_rw [inner_mat_self]
      rw [← materialDeriv_apply v
        (fun s z ↦ (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, φ i * φ j * A s z i j)]
      rw [materialDeriv_const_mul (DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum
          fun j _ ↦ (hAt i j).const_mul _) (DifferentiableAt.fun_sum fun i _ ↦
          DifferentiableAt.fun_sum fun j _ ↦ (hAy i j).const_mul _),
        materialDeriv_sum _ (fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ (hAt i j).const_mul _)
          (fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ (hAy i j).const_mul _)]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [materialDeriv_sum _ (fun j _ ↦ (hAt i j).const_mul _) (fun j _ ↦ (hAy i j).const_mul _)]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [materialDeriv_const_mul (v := v) (f := fun s z ↦ A s z i j) (hAt i j) (hAy i j),
          matrixMaterialDeriv_apply]
    have hdφ : ⟪gradient (fun ψ ↦ (1 / 2 : ℝ) * ⟪ψ, (A t y).toEuclideanLin ψ⟫_ℝ) φ,
          gradient (fun z ↦ ⟪v t z, φ⟫_ℝ) y⟫_ℝ =
        (1 / 2 : ℝ) * ⟪φ, (driftJacobian v t y * A t y +
          A t y * (driftJacobian v t y)ᵀ).toEuclideanLin φ⟫_ℝ := by
      rw [(gradient_drift_and_quadForm hvy (hAsym t y) φ).2,
        (gradient_drift_and_quadForm hvy (hAsym t y) φ).1]
      have h1 : ⟪(A t y).toEuclideanLin φ, (driftJacobian v t y)ᵀ.toEuclideanLin φ⟫_ℝ =
          ⟪φ, (A t y * (driftJacobian v t y)ᵀ).toEuclideanLin φ⟫_ℝ := by
        rw [real_inner_comm, ← inner_lin_symm (hAsym t y)]; simp [Matrix.toLpLin_mul_same]
      have h2 : ⟪φ, (A t y * (driftJacobian v t y)ᵀ).toEuclideanLin φ⟫_ℝ =
          ⟪φ, (driftJacobian v t y * A t y).toEuclideanLin φ⟫_ℝ := by
        rw [inner_lin_transpose]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
          (hAsym t y).eq, real_inner_comm]
      rw [h1, map_add (Matrix.toEuclideanLin), LinearMap.add_apply, inner_add_right, ← h2]; ring
    rw [contactPoissonBracket_def, ← add_sub_assoc, hmat, hdφ,
      map_sub (Matrix.toEuclideanLin), LinearMap.sub_apply, inner_sub_right]; ring
  simp_rw [hquad, mul_eq_zero, show (1 / 2 : ℝ) ≠ 0 by norm_num, false_or]
  refine ⟨fun h ↦ sub_eq_zero.mp (eq_zero_of_symm_quad ?_ h), fun h φ ↦ by
    rw [h, sub_self, map_zero, LinearMap.zero_apply, inner_zero_right]⟩
  ext i j; simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply]
  have hAs : ∀ s z a b, A s z a b = A s z b a := fun s z a b ↦
    congrArg (fun M : Matrix ι ι ℝ ↦ M b a) (hAsym s z).eq
  have hMD : matrixMaterialDeriv v A t y i j = matrixMaterialDeriv v A t y j i := by
    simp only [matrixMaterialDeriv_apply, materialDeriv_apply]
    rw [show (fun s ↦ A s y i j) = fun s ↦ A s y j i from funext fun s ↦ hAs s y i j,
      show (fun z ↦ A t z i j) = fun z ↦ A t z j i from funext fun z ↦ hAs t z i j]
  rw [hMD, sub_right_inj, add_comm]; congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_
  · rw [hAs t y j k, mul_comm]
  · rw [hAs t y i k, mul_comm]

/-- Symmetry, idempotence, and normal-annihilation of `levelSetProjector H₀ t y`. -/
theorem levelSetProjector_properties (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ) (t : ℝ)
    (y : EuclideanSpace ℝ ι) :
    (levelSetProjector H₀ t y).IsSymm ∧
      levelSetProjector H₀ t y * levelSetProjector H₀ t y = levelSetProjector H₀ t y ∧
      (levelSetProjector H₀ t y).toEuclideanLin (gradient (H₀ t) y) = 0 ∧
      (gradient (H₀ t) y = 0 → levelSetProjector H₀ t y = 1) := by
  refine ⟨?_, ?_, ?_, fun hg ↦ by simp [levelSetProjector_def, hg]⟩ <;>
    rw [levelSetProjector_def] <;> split_ifs with hg
  · exact Matrix.isSymm_one
  · ext i j; simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, rankOneOuter_apply, smul_eq_mul, eq_comm, mul_comm]
  · simp
  · set g := gradient (H₀ t) y
    have hrr : rankOneOuter g g * rankOneOuter g g = ‖g‖ ^ 2 • rankOneOuter g g := by
      ext i j; simp only [Matrix.mul_apply, Matrix.smul_apply, rankOneOuter_apply, smul_eq_mul]
      calc ∑ k : ι, g i * g k * (g k * g j) = (∑ k : ι, g k * g k) * (g i * g j) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ‖g‖ ^ 2 * (g i * g j) := by rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; rfl
    simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hrr, inv_mul_cancel₀ (pow_ne_zero 2 hg), one_smul]; abel
  · rw [norm_eq_zero.mp hg, map_zero]
  · have hlin : (rankOneOuter (gradient (H₀ t) y) (gradient (H₀ t) y)).toEuclideanLin
        (gradient (H₀ t) y) = ‖gradient (H₀ t) y‖ ^ 2 • gradient (H₀ t) y := by
      ext i; simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, rankOneOuter_apply,
        PiLp.smul_apply, smul_eq_mul]
      calc ∑ j : ι, gradient (H₀ t) y i * gradient (H₀ t) y j * gradient (H₀ t) y j
          = gradient (H₀ t) y i * ∑ j : ι, gradient (H₀ t) y j * gradient (H₀ t) y j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ‖gradient (H₀ t) y‖ ^ 2 * gradient (H₀ t) y i := by
              rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, mul_comm]; rfl
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Matrix.toLpLin_one,
      LinearMap.id_apply, hlin, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hg), one_smul, sub_self]

/-- **Steps 2–4 of `prop:transport-deg`**: four-block decomposition of `M`, projector annihilation
(`eq:A-projector-kill`), dyadic `R_A` (`eq:RA-dyadic`), and projected Lie transport equivalence. -/
theorem projectedLieTransport_iff_secondOrder_consistency
    {H₀ : ℝ → EuclideanSpace ℝ ι → ℝ} {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ} {t : ℝ} {y : EuclideanSpace ℝ ι}
    (hAt : ∀ i j, DifferentiableAt ℝ (fun s ↦ A s y i j) t)
    (hAy : ∀ i j, DifferentiableAt ℝ (fun z ↦ A t z i j) y)
    (hvy : DifferentiableAt ℝ (v t) y) (hAsym : ∀ s z, (A s z).IsSymm)
    (hdeg : (A t y).toEuclideanLin (gradient (H₀ t) y) = 0) :
    let P := levelSetProjector H₀ t y; let M := driftJacobian v t y; let g := gradient (H₀ t) y
    let w := (A t y).toEuclideanLin (Mᵀ.toEuclideanLin g)
    (M = reducedJacobian H₀ v t y + P * M * (1 - P) + (1 - P) * M * P + (1 - P) * M * (1 - P)) ∧
      (A t y * (1 - P) = 0 ∧ (1 - P) * A t y = 0 ∧ P * A t y = A t y ∧ A t y * P = A t y) ∧
      rotationalCompensator H₀ v A t y =
        (if ‖g‖ = 0 then 0 else (‖g‖ ^ 2)⁻¹ • (rankOneOuter g w + rankOneOuter w g)) ∧
      M * A t y + A t y * Mᵀ =
        reducedJacobian H₀ v t y * A t y + A t y * (reducedJacobian H₀ v t y)ᵀ +
          rotationalCompensator H₀ v A t y ∧
      ((∀ φ, deriv (fun s ↦ (1 / 2 : ℝ) * ⟪φ, (A s y).toEuclideanLin φ⟫_ℝ) t +
          contactPoissonBracket (fun s z ψ ↦ (1 / 2 : ℝ) * ⟪ψ, (A s z).toEuclideanLin ψ⟫_ℝ)
            (fun s z ψ ↦ ⟪v s z, ψ⟫_ℝ) t y φ = 0) ↔
        matrixMaterialDeriv v A t y =
          reducedJacobian H₀ v t y * A t y + A t y * (reducedJacobian H₀ v t y)ᵀ +
            rotationalCompensator H₀ v A t y) := by
  intro P M g w
  have hmul_r : ∀ B : Matrix ι ι ℝ, ∀ u u' : EuclideanSpace ℝ ι,
      B * rankOneOuter u u' = rankOneOuter (B.toEuclideanLin u) u' := fun B u u' ↦ by
    ext i j; simp only [Matrix.mul_apply, rankOneOuter_apply, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hr_mul : ∀ u u' : EuclideanSpace ℝ ι, ∀ B : Matrix ι ι ℝ,
      rankOneOuter u u' * B = rankOneOuter u (Bᵀ.toEuclideanLin u') := fun u u' B ↦ by
    ext i j; simp only [Matrix.mul_apply, rankOneOuter_apply, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Matrix.transpose_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hkill : A t y * (1 - P) = 0 := by
    dsimp only [P]; rw [levelSetProjector_def]; split_ifs
    · simp
    · rw [sub_sub_cancel, Matrix.mul_smul, hmul_r, hdeg]; ext i j; simp
  have hkillL : (1 - P) * A t y = 0 := by
    rw [← Matrix.transpose_transpose ((1 - P) * A t y), Matrix.transpose_mul, (hAsym t y).eq,
      Matrix.transpose_sub, Matrix.transpose_one,
      (levelSetProjector_properties H₀ t y).1.eq, hkill, Matrix.transpose_zero]
  have hPA : P * A t y = A t y := (sub_eq_zero.mp (by simpa [sub_mul] using hkillL)).symm
  have hAP : A t y * P = A t y := (sub_eq_zero.mp (by simpa [mul_sub] using hkill)).symm
  have hproj : M * A t y + A t y * Mᵀ =
      reducedJacobian H₀ v t y * A t y + A t y * (reducedJacobian H₀ v t y)ᵀ +
        rotationalCompensator H₀ v A t y := by
    rw [reducedJacobian_def, rotationalCompensator_def, Matrix.transpose_mul, Matrix.transpose_mul,
      (levelSetProjector_properties H₀ t y).1.eq]
    calc M * A t y + A t y * Mᵀ
        = (P + (1 - P)) * M * A t y + (A t y * P) * Mᵀ * P + A t y * Mᵀ * (1 - P) := by
            rw [add_sub_cancel, one_mul, hAP, add_assoc, ← mul_add, add_sub_cancel, mul_one]
      _ = P * M * P * A t y + A t y * (P * (Mᵀ * P)) +
            ((1 - P) * M * A t y + A t y * Mᵀ * (1 - P)) := by
            rw [Matrix.mul_assoc (P * M) P (A t y), hPA]
            simp only [add_mul, Matrix.mul_assoc]; abel
  refine ⟨by rw [reducedJacobian_def]; simp only [sub_mul, mul_sub, one_mul, mul_one]; abel,
    ⟨hkill, hkillL, hPA, hAP⟩, ?_, hproj, ?_⟩
  · dsimp only [g, w]; rw [rotationalCompensator_def, levelSetProjector_def]; split_ifs
    · simp
    · rw [sub_sub_cancel, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, hr_mul,
        Matrix.mul_smul, hmul_r, Matrix.transpose_mul, (hAsym t y).eq]
      simp_rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]; rw [← smul_add]
  · rw [secondOrder_consistency_iff_standardLie v A hAt hAy hvy hAsym, hproj]

/-- **Step 5 of `prop:transport-deg`**: `D(∇H₀)/Dt = -Mᵀ ∇H₀`, degeneracy preservation
`D(A ∇H₀)/Dt = 0` (`eq:constraint-preserved-final`), and `A.rank ≤ n - 1`
(`subsec:degeneracy-geom`). -/
theorem materialDeriv_degeneracy_and_rank_bound {H₀ : ℝ → EuclideanSpace ℝ ι → ℝ}
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ} {t : ℝ} {y : EuclideanSpace ℝ ι}
    (hH₀ : ContDiffAt ℝ 2 (Function.uncurry H₀) (t, y)) (hvy : DifferentiableAt ℝ (v t) y)
    (hAt : ∀ i j, DifferentiableAt ℝ (fun s ↦ A s y i j) t)
    (hAy : ∀ i j, DifferentiableAt ℝ (fun z ↦ A t z i j) y)
    (htrans : ∀ᶠ z in 𝓝 y, materialDeriv v H₀ t z = 0)
    (hAsym : ∀ s z, (A s z).IsSymm) (hdeg : (A t y).toEuclideanLin (gradient (H₀ t) y) = 0)
    (hLie : matrixMaterialDeriv v A t y =
      reducedJacobian H₀ v t y * A t y + A t y * (reducedJacobian H₀ v t y)ᵀ +
        rotationalCompensator H₀ v A t y) :
    (∀ i, materialDeriv v (fun s z ↦ gradient (H₀ s) z i) t y =
        -((driftJacobian v t y)ᵀ.toEuclideanLin (gradient (H₀ t) y)) i) ∧
      (∀ i, materialDeriv v (fun s z ↦ ((A s z).toEuclideanLin (gradient (H₀ s) z)) i) t y = 0) ∧
      (gradient (H₀ t) y ≠ 0 →
        Module.finrank ℝ (LinearMap.range (A t y).toEuclideanLin) ≤ Fintype.card ι - 1 ∧
          (A t y).rank ≤ Fintype.card ι - 1) := by
  have hH₀_ev := (hH₀.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt (by simp)
  have hfH₀ := (hH₀.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hg : ∀ j : ι, HasDerivAt (fun s ↦ gradient (H₀ s) y j)
      (fderiv ℝ (fderiv ℝ (Function.uncurry H₀)) (t, y) (1, 0) (0, EuclideanSpace.single j 1)) t ∧
      DifferentiableAt ℝ (fun z ↦ gradient (H₀ t) z j) y := fun j ↦ by
    let eⱼ : EuclideanSpace ℝ ι := EuclideanSpace.single j 1
    have hgrad : ∀ᶠ p : ℝ × EuclideanSpace ℝ ι in 𝓝 (t, y),
        gradient (H₀ p.1) p.2 j = fderiv ℝ (Function.uncurry H₀) p (0, eⱼ) :=
      hH₀_ev.mono fun p hp ↦ by
        rw [grad_coord_eq_fderiv]
        exact congrArg (fun L : _ →L[ℝ] ℝ ↦ L eⱼ)
          (hp.hasFDerivAt.comp p.2 ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))).fderiv
    exact ⟨((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), eⱼ)).hasFDerivAt.comp_hasDerivAt t
        (hasDeriv_fst hfH₀)).congr_of_eventuallyEq
        (((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually hgrad),
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), eⱼ)).differentiableAt.comp y
        (hfH₀.comp y (DifferentiableAt.prodMk (differentiableAt_const t)
          differentiableAt_id))).congr_of_eventuallyEq
        (((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually hgrad)⟩
  have hgrad_ev : ∀ i, materialDeriv v (fun s z ↦ gradient (H₀ s) z i) t y =
      -((driftJacobian v t y)ᵀ.toEuclideanLin (gradient (H₀ t) y)) i := fun i ↦ by
    let eᵢ : EuclideanSpace ℝ ι := EuclideanSpace.single i 1
    have hC2y : ContDiffAt ℝ 2 (H₀ t) y := hH₀.comp y (contDiffAt_const.prodMk contDiffAt_id)
    have hgrad_diff := (hC2y.gradient_right (m := 1) (by norm_num)).differentiableAt (by simp)
    have hsym := TauCeti.isSymmetric_of_hasFDerivAt_gradient
      ((hC2y.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by simp))
      hgrad_diff.hasFDerivAt
    have hd_coord : HasFDerivAt (fun z ↦ gradient (H₀ t) z i)
        ((innerSL ℝ (EuclideanSpace.basisFun ι ℝ i)).comp (fderiv ℝ (gradient (H₀ t)) y)) y := by
      rw [show (fun z ↦ gradient (H₀ t) z i) =
          fun z ↦ ⟪EuclideanSpace.basisFun ι ℝ i, gradient (H₀ t) z⟫_ℝ from funext fun z ↦
        (EuclideanSpace.basisFun_inner (𝕜 := ℝ) (ι := ι) (gradient (H₀ t) z) i).symm]
      exact (innerSL ℝ (EuclideanSpace.basisFun ι ℝ i)).hasFDerivAt.comp y hgrad_diff.hasFDerivAt
    have h_hess : ⟪v t y, fderiv ℝ (gradient (H₀ t)) y eᵢ⟫_ℝ =
        ⟪v t y, gradient (fun z ↦ gradient (H₀ t) z i) y⟫_ℝ := by
      calc ⟪v t y, fderiv ℝ (gradient (H₀ t)) y eᵢ⟫_ℝ
          = ⟪fderiv ℝ (gradient (H₀ t)) y eᵢ, v t y⟫_ℝ := real_inner_comm _ _
        _ = ⟪eᵢ, fderiv ℝ (gradient (H₀ t)) y (v t y)⟫_ℝ := hsym eᵢ (v t y)
        _ = ⟪v t y, gradient (fun z ↦ gradient (H₀ t) z i) y⟫_ℝ := by
            dsimp only [eᵢ]
            rw [← EuclideanSpace.basisFun_apply (𝕜 := ℝ) (ι := ι) i, ← innerSL_apply_apply ℝ,
              ← ContinuousLinearMap.comp_apply, ← hd_coord.fderiv, ← inner_gradient_left,
              real_inner_comm]
    have htot0 : fderiv ℝ (fun z ↦ materialDeriv v H₀ t z) y eᵢ = 0 := by
      rw [EventuallyEq.fderiv_eq htrans]; simp
    have hsum_d : HasFDerivAt (fun z ↦ materialDeriv v H₀ t z)
        (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : EuclideanSpace ℝ ι))).comp
            ((fderiv ℝ (fderiv ℝ (Function.uncurry H₀)) (t, y)).comp
              (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ ι)))) +
          ((fderivInnerCLM ℝ (v t y, gradient (H₀ t) y)).comp
            ((fderiv ℝ (v t) y).prod (fderiv ℝ (gradient (H₀ t)) y)))) y := by
      simpa only [materialDeriv_apply, Function.uncurry_apply_pair] using
        (hasFDerivAt_deriv_fst hH₀).fun_add (hvy.hasFDerivAt.inner ℝ hgrad_diff.hasFDerivAt)
    rw [hsum_d.fderiv] at htot0
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, fderiv_eq_jac_lin,
      ContinuousLinearMap.apply_apply] at htot0
    have hM : ⟪(driftJacobian v t y).toEuclideanLin eᵢ, gradient (H₀ t) y⟫_ℝ =
        ((driftJacobian v t y)ᵀ.toEuclideanLin (gradient (H₀ t) y)) i := by
      dsimp only [eᵢ]; rw [real_inner_comm, inner_lin_transpose, real_inner_comm,
        ← EuclideanSpace.basisFun_apply (𝕜 := ℝ) (ι := ι) i,
        EuclideanSpace.basisFun_inner (𝕜 := ℝ) (ι := ι)]
    rw [materialDeriv_apply, (hg i).1.deriv, ← (hH₀.isSymmSndFDerivAt (by simp)).eq (0, eᵢ) (1, 0)]
    linarith [h_hess, hM, htot0]
  refine ⟨hgrad_ev, fun i ↦ ?_, fun hgn ↦ ?_⟩
  · have hexp : (fun s z ↦ ((A s z).toEuclideanLin (gradient (H₀ s) z)) i) =
        fun s z ↦ ∑ j : ι, A s z i j * gradient (H₀ s) z j :=
      funext fun s ↦ funext fun z ↦ by simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hexp, materialDeriv_sum Finset.univ (f := fun j s z ↦ A s z i j * gradient (H₀ s) z j)
      (fun j _ ↦ (hAt i j).fun_mul (hg j).1.differentiableAt)
      (fun j _ ↦ (hAy i j).fun_mul (hg j).2)]
    have hproj := (projectedLieTransport_iff_secondOrder_consistency hAt hAy hvy hAsym hdeg).2.2.2.1
    calc ∑ j : ι, materialDeriv v (fun s z ↦ A s z i j * gradient (H₀ s) z j) t y
        = ∑ j : ι, (matrixMaterialDeriv v A t y i j * gradient (H₀ t) y j -
            A t y i j * ((driftJacobian v t y)ᵀ.toEuclideanLin (gradient (H₀ t) y)) j) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [materialDeriv_mul (v := v) (f := fun s z ↦ A s z i j)
                (g := fun s z ↦ gradient (H₀ s) z j)
                (hAt i j) (hg j).1.differentiableAt (hAy i j) (hg j).2,
              matrixMaterialDeriv_apply, hgrad_ev j]; ring
      _ = ((matrixMaterialDeriv v A t y).toEuclideanLin (gradient (H₀ t) y)) i -
            ((A t y).toEuclideanLin ((driftJacobian v t y)ᵀ.toEuclideanLin (gradient (H₀ t) y)))
              i := by
          simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_sub_distrib]
      _ = 0 := by
          rw [hLie, ← hproj]; simp [Matrix.toLpLin_mul_same, hdeg]
  · have hker : 1 ≤ Module.finrank ℝ (LinearMap.ker (A t y).toEuclideanLin) :=
      Nat.succ_le_iff.mpr (Module.finrank_pos_iff.mpr
        ⟨⟨gradient (H₀ t) y, LinearMap.mem_ker.mpr hdeg⟩, 0, fun h ↦ hgn (congrArg Subtype.val h)⟩)
    have hrn := LinearMap.finrank_range_add_finrank_ker (A t y).toEuclideanLin
    rw [finrank_euclideanSpace] at hrn
    exact ⟨by omega, by rw [Matrix.rank_eq_finrank_range_toEuclideanLin]; omega⟩

end TransportAndDegeneracy

/-! ### Zero-order contact potential `H⁽⁰⁾` (`prop:H0-construction`, remarks) -/

section ZeroOrderPotential

variable {ι : Type*} [Fintype ι]

private lemma div_smul [DecidableEq ι] {ρ : EuclideanSpace ℝ ι → ℝ}
    {w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {y : EuclideanSpace ℝ ι}
    (hρ : DifferentiableAt ℝ ρ y) (hw : DifferentiableAt ℝ w y) :
    spatialDivergence (fun z ↦ ρ z • w z) y =
      ⟪w y, gradient ρ y⟫_ℝ + ρ y * spatialDivergence w y := by
  rw [spatialDivergence_def, spatialDivergence_def, Finset.mul_sum,
    show ∑ i : ι, (fderiv ℝ (fun z ↦ ρ z • w z) y (EuclideanSpace.single i 1)) i =
      ∑ i : ι, (fderiv ℝ ρ y (EuclideanSpace.single i 1) * w y i +
        ρ y * (fderiv ℝ w y (EuclideanSpace.single i 1)) i) from Finset.sum_congr rfl fun i _ ↦ by
      rw [(hρ.hasFDerivAt.fun_smul hw.hasFDerivAt).fderiv]; simp [smul_eq_mul, add_comm],
    Finset.sum_add_distrib]
  congr 1; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact (Finset.sum_congr rfl fun i _ ↦ by rw [grad_coord_eq_fderiv, mul_comm]).symm

/-- **Logarithmic continuity equivalence (`eq:liouville-steady`)**:
`∇ · (ρ v) = 0 ↔ ⟨v, ∇ ln ρ⟩ = σ`. -/
theorem liouville_iff_inner_grad_log_eq_contractionRate [DecidableEq ι]
    {ρ : EuclideanSpace ℝ ι → ℝ} {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {t : ℝ} {y : EuclideanSpace ℝ ι} (hρ : DifferentiableAt ℝ ρ y) (hρ_pos : 0 < ρ y)
    (hv : DifferentiableAt ℝ (v t) y) :
    spatialDivergence (fun z ↦ ρ z • v t z) y = 0 ↔
      ⟪v t y, gradient (fun z ↦ Real.log (ρ z)) y⟫_ℝ = contractionRate v t y := by
  have hgrad_log : gradient (fun z ↦ Real.log (ρ z)) y = (ρ y)⁻¹ • gradient ρ y := by
    rw [gradient, gradient, (hρ.hasFDerivAt.log hρ_pos.ne').fderiv, map_smul]
  rw [div_smul hρ hv, hgrad_log, real_inner_smul_right, contractionRate_apply]
  have hne := hρ_pos.ne'
  rw [show ⟪v t y, gradient ρ y⟫_ℝ + ρ y * spatialDivergence (v t) y =
      ρ y * ((ρ y)⁻¹ * ⟪v t y, gradient ρ y⟫_ℝ + spatialDivergence (v t) y) by
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hne, one_mul], mul_eq_zero, or_iff_right hne]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Zeroth-order transport of `H⁽⁰⁾` (`prop:H0-construction`)**: `DH⁽⁰⁾/Dt = 0`. -/
theorem zeroOrderPotential_materialDeriv_eq_zero
    {γ₀ ρ₀ : ℝ} {ρ : EuclideanSpace ℝ ι → ℝ} {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {flow : ℝ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {t : ℝ} {y : EuclideanSpace ℝ ι}
    (hflow_id : ∀ s z, flow s s z = z) (hflow_comp : ∀ r s u z, flow r s (flow s u z) = flow r u z)
    (hflow_ode : ∀ s u z, HasDerivAt (fun τ ↦ flow τ u z) (v s (flow s u z)) s)
    (hflow_smooth : ContDiffAt ℝ 1 (fun p : ℝ × ℝ × EuclideanSpace ℝ ι ↦ flow p.1 p.2.1 p.2.2)
      (0, t, y))
    (hρ : DifferentiableAt ℝ ρ (flow 0 t y)) (hρ_pos : 0 < ρ (flow 0 t y)) (hρ₀ : 0 < ρ₀) :
    materialDeriv v (zeroOrderPotential γ₀ ρ₀ ρ (fun τ z ↦ flow 0 τ z)) t y = 0 := by
  let F : ℝ × ℝ × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun p ↦ flow p.1 p.2.1 p.2.2
  have hF := hflow_smooth.differentiableAt (by simp)
  have hF' : DifferentiableAt ℝ F (0, t, flow t t y) := by rwa [hflow_id t y]
  have hconst : HasDerivAt (fun s ↦ F (0, s, flow s t y)) 0 t := by
    rw [show (fun s ↦ F (0, s, flow s t y)) = fun _ ↦ flow 0 t y from
      funext fun s ↦ hflow_comp 0 s t y]; exact hasDerivAt_const t (flow 0 t y)
  have hflow_deriv0 : fderiv ℝ F (0, t, y) (0, 1, v t y) = 0 := by
    have h0 := (hF'.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t (0 : ℝ)).prodMk
      ((hasDerivAt_id' t).prodMk (by simpa [hflow_id t y] using hflow_ode t t y)))
      ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [hflow_id t y] at h0; exact h0.unique hconst
  have hds : HasDerivAt (fun s ↦ flow 0 s y) (fderiv ℝ F (0, t, y) (0, 1, 0)) t :=
    (hF.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t (0 : ℝ)).prodMk
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y)))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hdy : HasFDerivAt (fun z ↦ flow 0 t z) ((fderiv ℝ F (0, t, y)).comp
      ((0 : EuclideanSpace ℝ ι →L[ℝ] ℝ).prod
        ((0 : EuclideanSpace ℝ ι →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)))) y :=
    (hF.hasFDerivAt.comp y ((hasFDerivAt_const (0 : ℝ) y).prodMk
      ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y)))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  let g : EuclideanSpace ℝ ι → ℝ := fun w ↦ γ₀ * Real.log (ρ w / ρ₀)
  have hg : DifferentiableAt ℝ g (flow 0 t y) :=
    (((by simpa only [div_eq_mul_inv, mul_comm _ ρ₀⁻¹] using hρ.hasFDerivAt.const_mul ρ₀⁻¹ :
      HasFDerivAt (fun w ↦ ρ w / ρ₀) _ _).log
        (div_pos hρ_pos hρ₀).ne').differentiableAt).const_mul γ₀
  have hdg : HasDerivAt (fun s ↦ g (flow 0 s y))
      (fderiv ℝ g (flow 0 t y) (fderiv ℝ F (0, t, y) (0, 1, 0))) t :=
    (hg.hasFDerivAt.comp_hasDerivAt t hds).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hdyg : HasFDerivAt (fun z ↦ g (flow 0 t z))
      ((fderiv ℝ g (flow 0 t y)).comp ((fderiv ℝ F (0, t, y)).comp
        ((0 : EuclideanSpace ℝ ι →L[ℝ] ℝ).prod
          ((0 : EuclideanSpace ℝ ι →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _))))) y :=
    (hg.hasFDerivAt.comp y hdy).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  rw [materialDeriv_apply,
    show (fun s ↦ zeroOrderPotential γ₀ ρ₀ ρ (fun τ z ↦ flow 0 τ z) s y) =
      fun s ↦ g (flow 0 s y) from funext fun s ↦ zeroOrderPotential_apply ..,
    show zeroOrderPotential γ₀ ρ₀ ρ (fun τ z ↦ flow 0 τ z) t =
      fun z ↦ g (flow 0 t z) from funext fun z ↦ zeroOrderPotential_apply ..,
    hdg.deriv, real_inner_comm, inner_gradient_left, hdyg.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply,
    ContinuousLinearMap.id_apply]
  rw [← map_add, ← map_add,
    show ((0 : ℝ), (1 : ℝ), (0 : EuclideanSpace ℝ ι)) + ((0 : ℝ), (0 : ℝ), v t y) =
      ((0 : ℝ), (1 : ℝ), v t y) by ext <;> simp, hflow_deriv0, map_zero]

/-- **Integral representation of `H⁽⁰⁾` (`eq:H0-construction`)**, coboundary identity, and
uniform boundedness (`rmk:lnrho-coboundary`). -/
theorem zeroOrderPotential_eq_sub_integral_contractionRate [DecidableEq ι]
    {γ₀ ρ₀ : ℝ} {ρ : EuclideanSpace ℝ ι → ℝ} {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {flow : ℝ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hflow_id : ∀ s z, flow s s z = z)
    (hflow_ode : ∀ s u z, HasDerivAt (fun τ ↦ flow τ u z) (v s (flow s u z)) s)
    (hflow_cont : Continuous (fun p : ℝ × ℝ × EuclideanSpace ℝ ι ↦ flow p.1 p.2.1 p.2.2))
    (hv_smooth : ContDiff ℝ 1 (Function.uncurry v)) (hρ_smooth : ContDiff ℝ 1 ρ)
    (hρ_pos : ∀ z, 0 < ρ z) (hρ₀ : 0 < ρ₀)
    (hliouville : ∀ s z, spatialDivergence (fun w ↦ ρ w • v s w) z = 0)
    (t : ℝ) (y : EuclideanSpace ℝ ι) :
    (zeroOrderPotential γ₀ ρ₀ ρ (fun τ z ↦ flow 0 τ z) t y =
        γ₀ * (Real.log (ρ y / ρ₀) -
          ∫ τ in (0 : ℝ)..t, contractionRate v (t - τ) (flow (t - τ) t y)) ∧
      Real.log (ρ (flow 0 t y) / ρ y) =
        -∫ τ in (0 : ℝ)..t, contractionRate v (t - τ) (flow (t - τ) t y)) ∧
      ∀ {ρ_min ρ_max : ℝ}, 0 < γ₀ → 0 < ρ_min → (∀ z, ρ_min ≤ ρ z) → (∀ z, ρ z ≤ ρ_max) →
        γ₀ * Real.log (ρ_min / ρ₀) ≤ zeroOrderPotential γ₀ ρ₀ ρ (fun τ z ↦ flow 0 τ z) t y ∧
          zeroOrderPotential γ₀ ρ₀ ρ (fun τ z ↦ flow 0 τ z) t y ≤ γ₀ * Real.log (ρ_max / ρ₀) := by
  have hderiv_s : ∀ s : ℝ, HasDerivAt (fun τ ↦ Real.log (ρ (flow τ t y) / ρ₀))
      (contractionRate v s (flow s t y)) s := fun s ↦ by
    have hρ_diff := hρ_smooth.differentiable (by simp) (flow s t y)
    have hlog := (((by simpa only [div_eq_mul_inv, mul_comm _ ρ₀⁻¹] using
      hρ_diff.hasFDerivAt.const_mul ρ₀⁻¹ : HasFDerivAt (fun w ↦ ρ w / ρ₀) _ _).log
        (div_pos (hρ_pos _) hρ₀).ne').comp_hasDerivAt s (hflow_ode s t y)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
    have hv_diff := (hv_smooth.differentiable (by simp) (s, flow s t y)).comp (flow s t y)
      ((differentiableAt_const s).prodMk differentiableAt_id)
    have hgrad_eq : fderiv ℝ (fun w ↦ Real.log (ρ w / ρ₀)) (flow s t y) (v s (flow s t y)) =
        contractionRate v s (flow s t y) := by
      rw [show (fun w ↦ Real.log (ρ w / ρ₀)) = fun w ↦ Real.log (ρ w) - Real.log ρ₀ from
          funext fun w ↦ Real.log_div (hρ_pos w).ne' hρ₀.ne',
        fderiv_sub_const, ← inner_gradient_left, real_inner_comm]
      exact (liouville_iff_inner_grad_log_eq_contractionRate hρ_diff (hρ_pos _) hv_diff).mp
        (hliouville s _)
    have hc : (ρ (flow s t y) / ρ₀)⁻¹ * ρ₀⁻¹ = (ρ (flow s t y))⁻¹ := by
      field_simp [(hρ_pos _).ne', hρ₀.ne']
    refine hlog.congr_deriv ?_
    rw [← hgrad_eq, show (fun w ↦ Real.log (ρ w / ρ₀)) = fun w ↦ Real.log (ρ w) - Real.log ρ₀
        from funext fun w ↦ Real.log_div (hρ_pos w).ne' hρ₀.ne', fderiv_sub_const,
      (hρ_diff.hasFDerivAt.log (hρ_pos _).ne').fderiv]
    simp only [smul_apply, smul_eq_mul, ← mul_assoc, hc]
  have hcont_σ : Continuous (fun s ↦ contractionRate v s (flow s t y)) := by
    have hσ_eq : (fun s ↦ contractionRate v s (flow s t y)) =
        fun s ↦ -∑ i : ι, (fderiv ℝ (Function.uncurry v) (s, flow s t y)
          (0, EuclideanSpace.single i 1)) i := by
      funext s; rw [contractionRate_apply, spatialDivergence_def]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hd : HasFDerivAt (v s) ((fderiv ℝ (Function.uncurry v) (s, flow s t y)).comp
          (ContinuousLinearMap.inr ℝ ℝ _)) (flow s t y) :=
        (hv_smooth.differentiable (by simp) (s, flow s t y)).hasFDerivAt.comp (flow s t y)
          ((hasFDerivAt_const s (flow s t y)).prodMk (hasFDerivAt_id (flow s t y)))
      rw [hd.fderiv]; rfl
    have hfd_cont := (hv_smooth.continuous_fderiv (by simp)).comp (continuous_id.prodMk
      (hflow_cont.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ (t, y)))))
    rw [hσ_eq]; refine continuous_neg.comp (continuous_finsetSum Finset.univ fun i _ ↦
      (PiLp.continuous_apply 2 _ i).comp (hfd_cont.clm_apply
        (continuous_const : Continuous fun _ : ℝ ↦ ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)))))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ ↦ hderiv_s s) (hcont_σ.intervalIntegrable 0 t)
  rw [hflow_id t y] at hftc
  have hsub : (∫ s in (0 : ℝ)..t, contractionRate v s (flow s t y)) =
      ∫ τ in (0 : ℝ)..t, contractionRate v (t - τ) (flow (t - τ) t y) := by
    simpa [sub_self, sub_zero] using (intervalIntegral.integral_comp_sub_left
      (fun s ↦ contractionRate v s (flow s t y)) t (a := 0) (b := t)).symm
  refine ⟨⟨by rw [zeroOrderPotential_apply, ← hsub, hftc]; ring, ?_⟩,
    fun hγ₀ hmin_pos hmin hmax ↦ ?_⟩
  · rw [Real.log_div (hρ_pos _).ne' (hρ_pos _).ne', ← hsub]
    rw [Real.log_div (hρ_pos _).ne' hρ₀.ne', Real.log_div (hρ_pos _).ne' hρ₀.ne'] at hftc; linarith
  · rw [zeroOrderPotential_apply]
    exact ⟨mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hmin_pos hρ₀)
        (div_le_div_of_nonneg_right (hmin _) hρ₀.le)) hγ₀.le,
      mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos (hρ_pos _) hρ₀)
        (div_le_div_of_nonneg_right (hmax _) hρ₀.le)) hγ₀.le⟩

/-- **Separated ansatz (`prop:H0-construction` Steps 1–2)**: `∂_t H + ⟨v₀, ∇H⟩ = 0`
(`eq:master-formula`). -/
theorem autonomous_separated_ansatz_transport
    {v₀ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {Φ : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {S α : EuclideanSpace ℝ ι → ℝ} (hΦ_id : ∀ z, Φ 0 z = z)
    (hΦ_comp : ∀ s u z, Φ s (Φ u z) = Φ (s + u) z)
    (hΦ_ode : ∀ s z, HasDerivAt (fun τ ↦ Φ τ z) (v₀ (Φ s z)) s)
    (hΦ_smooth : ContDiff ℝ 1 (Function.uncurry Φ)) (hS : ContDiff ℝ 1 S) (hα : ContDiff ℝ 1 α)
    (hrel : ∀ z, ⟪v₀ z, gradient S z⟫_ℝ = α z) (t : ℝ) (y : EuclideanSpace ℝ ι) :
    materialDeriv (fun _ ↦ v₀)
      (fun s z ↦ S z - ∫ τ in (0 : ℝ)..s, α (Φ (-τ) z)) t y = 0 := by
  let g : EuclideanSpace ℝ ι → ℝ → ℝ := fun z τ ↦ α (Φ (-τ) z)
  have hg_smooth : ContDiff ℝ 1 (Function.uncurry g) :=
    hα.comp (hΦ_smooth.comp (contDiff_snd.neg.prodMk contDiff_fst))
  have hg_t : Continuous fun τ : ℝ ↦ g y τ :=
    hg_smooth.continuous.comp ((continuous_const : Continuous fun _ : ℝ ↦ y).prodMk continuous_id)
  have hdt := intervalIntegral.integral_hasDerivAt_right (hg_t.intervalIntegrable 0 t)
    (hg_t.stronglyMeasurableAtFilter volume (𝓝 t)) hg_t.continuousAt
  have hdy : HasFDerivAt (fun z ↦ ∫ τ in (0 : ℝ)..t, α (Φ (-τ) z))
      (∫ τ in (0 : ℝ)..t, fderiv ℝ (fun z ↦ α (Φ (-τ) z)) y) y :=
    intervalIntegral.hasFDerivAt_integral_of_contDiffOn (Metric.ball_mem_nhds y one_pos)
      hg_smooth.contDiffOn
  have hderiv_τ : ∀ τ : ℝ, HasDerivAt (fun σ ↦ α (Φ (-σ) y))
      (-fderiv ℝ α (Φ (-τ) y) (v₀ (Φ (-τ) y))) τ := fun τ ↦ by
    have h1 : HasDerivAt (fun σ ↦ Φ (-σ) y) (-v₀ (Φ (-τ) y)) τ := by
      simpa [Function.comp_def, neg_one_smul] using (hΦ_ode (-τ) y).scomp τ (hasDerivAt_neg τ)
    simpa [Function.comp_def, map_neg] using
      (hα.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt τ h1
  have hchain_z : ∀ τ : ℝ, fderiv ℝ (fun z ↦ α (Φ (-τ) z)) y (v₀ y) =
      fderiv ℝ α (Φ (-τ) y) (v₀ (Φ (-τ) y)) := fun τ ↦ by
    have hΦ_diff : DifferentiableAt ℝ (fun z ↦ Φ (-τ) z) y :=
      (hΦ_smooth.differentiable (by simp) (-τ, y)).comp y
        ((differentiableAt_const (-τ)).prodMk differentiableAt_id)
    have hΦ_diff' : DifferentiableAt ℝ (fun z ↦ Φ (-τ) z) (Φ 0 y) := by rwa [hΦ_id y]
    have h1 : HasDerivAt (fun s ↦ Φ (-τ) (Φ s y)) (fderiv ℝ (fun z ↦ Φ (-τ) z) y (v₀ y)) 0 := by
      have h1' := (hΦ_diff'.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (by simpa [hΦ_id y] using hΦ_ode 0 y)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      rwa [hΦ_id y] at h1'
    have h2 : HasDerivAt (fun s ↦ Φ (-τ + s) y) (v₀ (Φ (-τ) y)) 0 :=
      ((by simpa [add_zero] using hΦ_ode (-τ) y : HasDerivAt (fun τ' ↦ Φ τ' y) _ (-τ + 0)).scomp
        0 (by simpa using (hasDerivAt_const (0 : ℝ) (-τ)).fun_add (hasDerivAt_id' 0))).congr_deriv
        (one_smul ℝ _)
    have hv_eq := ((funext fun s ↦ hΦ_comp (-τ) s y) ▸ h1).unique h2
    change fderiv ℝ (α ∘ fun z ↦ Φ (-τ) z) y (v₀ y) = _
    rw [((hα.differentiable (by simp) _).hasFDerivAt.comp y hΦ_diff.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, hv_eq]
  have hLF : ⟪v₀ y, gradient (fun z ↦ ∫ τ in (0 : ℝ)..t, α (Φ (-τ) z)) y⟫_ℝ =
      α y - α (Φ (-t) y) := by
    have hv₀ : Continuous v₀ := by
      rw [show v₀ = fun z ↦ fderiv ℝ (Function.uncurry Φ) (0, z) (1, 0) from funext fun z ↦ by
        simpa [hΦ_id z] using (hΦ_ode 0 z).unique
          (hasDeriv_fst (hΦ_smooth.differentiable (by simp) (0, z)))]
      exact ((hΦ_smooth.continuous_fderiv (by simp)).comp
        (continuous_const.prodMk continuous_id)).clm_apply continuous_const
    have hcont_f : Continuous (fun τ ↦ fderiv ℝ (fun z ↦ α (Φ (-τ) z)) y) := by
      have hd : ∀ τ, HasFDerivAt (fun z ↦ g z τ) ((fderiv ℝ (Function.uncurry g) (y, τ)).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ ι) ℝ)) y := fun τ ↦
        ((hg_smooth.differentiable (by simp) (y, τ)).hasFDerivAt.comp y
          ((hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const τ y))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      rw [show (fun τ ↦ fderiv ℝ (fun z ↦ α (Φ (-τ) z)) y) = fun τ ↦
          (fderiv ℝ (Function.uncurry g) (y, τ)).comp (ContinuousLinearMap.inl ℝ _ _) from
        funext fun τ ↦ (hd τ).fderiv]
      exact ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ ι)
        (EuclideanSpace ℝ ι × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ _ _)).continuous.comp
        ((hg_smooth.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id))
    have hpath : Continuous (fun τ : ℝ ↦ Φ (-τ) y) :=
      hΦ_smooth.continuous.comp
        (continuous_neg.prodMk (continuous_const : Continuous fun _ : ℝ ↦ y))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun τ _ ↦ ((hderiv_τ τ).neg).congr_deriv (neg_neg _))
      ((((hα.continuous_fderiv (by simp)).comp hpath).clm_apply (hv₀.comp hpath)).intervalIntegrable
        0 t)
    rw [real_inner_comm, inner_gradient_left, hdy.fderiv,
      ContinuousLinearMap.intervalIntegral_apply (hcont_f.intervalIntegrable 0 t)]
    simp_rw [hchain_z]; rw [hftc]; simp only [Pi.neg_apply, neg_zero, hΦ_id y]; ring
  have h_sub_grad : gradient (fun z ↦ S z - ∫ τ in (0 : ℝ)..t, α (Φ (-τ) z)) y =
      gradient S y - gradient (fun z ↦ ∫ τ in (0 : ℝ)..t, α (Φ (-τ) z)) y := by
    rw [gradient, gradient, gradient,
      ((hS.differentiable (by simp) y).hasFDerivAt.fun_sub hdy).fderiv, hdy.fderiv, map_sub]
  rw [materialDeriv_apply, deriv_const_sub, hdt.deriv, h_sub_grad, inner_sub_right, hrel y, hLF]
  ring

/-- **Divergence theorem & vanishing mean contraction rate (`rmk:mean-sigma-zero`)**:
`∫ ∇ · w = 0` for integrable fields on `ℝⁿ`, hence `∫ σ(t, y) ρ(y) dy = 0`. -/
theorem integral_spatialDivergence_and_contractionRate_eq_zero [DecidableEq ι]
    {w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hw_diff : Differentiable ℝ w)
    (hw_int : ∀ i : ι, Integrable (fun y ↦ w y i))
    (hdw_int : ∀ i : ι, Integrable (fun y ↦ (fderiv ℝ w y (EuclideanSpace.single i 1)) i)) :
    (∫ y : EuclideanSpace ℝ ι, spatialDivergence w y = 0) ∧
      ∀ {ρ : EuclideanSpace ℝ ι → ℝ} {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {t : ℝ},
        Differentiable ℝ ρ → (∀ z, 0 < ρ z) → Differentiable ℝ (v t) →
        (∀ z, spatialDivergence (fun u ↦ ρ u • v t u) z = 0) →
        (∀ i : ι, Integrable (fun z ↦ (Real.log (ρ z) * ρ z) * v t z i)) →
        (∀ i : ι, Integrable (fun z ↦
          (fderiv ℝ (fun u ↦ (Real.log (ρ u) * ρ u) • v t u) z (EuclideanSpace.single i 1)) i)) →
        ∫ y : EuclideanSpace ℝ ι, contractionRate v t y * ρ y = 0 := by
  have hdiv0 : ∀ {u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}, Differentiable ℝ u →
      (∀ i : ι, Integrable (fun y ↦ u y i)) →
      (∀ i : ι, Integrable (fun y ↦ (fderiv ℝ u y (EuclideanSpace.single i 1)) i)) →
      ∫ y : EuclideanSpace ℝ ι, spatialDivergence u y = 0 := by
    intro u hu_diff hu_int hdu_int
    simp_rw [spatialDivergence_def]; rw [MeasureTheory.integral_finsetSum _ fun i _ ↦ hdu_int i]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
    let e₀ : Fin (k + 1) ≃ ι := (Fin.castOrderIso hk).symm.toEquiv.trans (Fintype.equivFin ι).symm
    let i₀ : Fin (k + 1) := e₀.symm i
    let e : ℝ × (Fin k → ℝ) ≃ᵐ EuclideanSpace ℝ ι :=
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i₀).symm.trans
        (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e₀)).trans (MeasurableEquiv.toLp 2 (ι → ℝ))
    have he_mp : MeasurePreserving e (volume.prod volume) volume :=
      (PiLp.volume_preserving_toLp ι).comp
        ((MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : ι ↦ ℝ) e₀).comp
          (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i₀).symm)
    rw [← he_mp.integral_comp e.measurableEmbedding]
    have hint_prod : Integrable (fun z : ℝ × (Fin k → ℝ) ↦
        (fderiv ℝ u (e z) (EuclideanSpace.single i 1)) i) (volume.prod volume) :=
      (he_mp.integrable_comp_emb e.measurableEmbedding).mpr (hdu_int i)
    have hint_u_prod : Integrable (fun z : ℝ × (Fin k → ℝ) ↦ u (e z) i) (volume.prod volume) :=
      (he_mp.integrable_comp_emb e.measurableEmbedding).mpr (hu_int i)
    rw [integral_prod_symm _ hint_prod]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hint_prod.prod_left_ae, hint_u_prod.prod_left_ae] with x' hdu_slice hu_slice
    have hslice_eq : ∀ s : ℝ, e (s, x') = e (0, x') + s • EuclideanSpace.single i 1 := fun s ↦ by
      ext j
      have hj : ∀ s' : ℝ, (e (s', x')) j =
          Fin.insertNth (α := fun _ ↦ ℝ) i₀ s' x' (e₀.symm j) := fun s' ↦ by
        simpa [e, MeasurableEquiv.coe_piCongrLeft, MeasurableEquiv.piFinSuccAbove_symm_apply,
          Fin.insertNthEquiv] using Equiv.piCongrLeft_apply_apply (fun _ : ι ↦ ℝ) (e := e₀)
            (Fin.insertNth (α := fun _ ↦ ℝ) i₀ s' x') (e₀.symm j)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]; rw [hj s, hj 0]
      by_cases hji : j = i
      · subst hji; simp [i₀]
      · have hne_i : e₀.symm j ≠ i₀ := fun h ↦ hji (by simpa [i₀] using congrArg e₀ h)
        obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hne_i
        rw [← hm, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]; simp [hji]
    exact integral_eq_zero_of_hasDerivAt_of_integrable (fun s ↦
      (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt s
        ((hu_diff (e (s, x'))).hasFDerivAt.comp_hasDerivAt s (by
          rw [funext hslice_eq]; simpa using (hasDerivAt_const s (e (0, x'))).fun_add
            ((hasDerivAt_id' s).smul_const (EuclideanSpace.single i 1))))) hdu_slice hu_slice
  refine ⟨hdiv0 hw_diff hw_int hdw_int,
    fun {ρ} {v} {t} hρ_diff hρ_pos hv_diff hliouville hwi hdw_i ↦ ?_⟩
  let u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun z ↦ Real.log (ρ z) • (ρ z • v t z)
  have hu_eq : u = fun z ↦ (Real.log (ρ z) * ρ z) • v t z := funext fun z ↦ by simp [u, mul_smul]
  have hlog_diff : Differentiable ℝ (fun z ↦ Real.log (ρ z)) :=
    fun z ↦ (Real.hasDerivAt_log (hρ_pos z).ne').differentiableAt.comp z (hρ_diff z)
  have hdiv : ∀ z, spatialDivergence u z = contractionRate v t z * ρ z := fun z ↦ by
    have hsp := div_smul (hlog_diff z) ((hρ_diff.smul hv_diff) z)
    change spatialDivergence u z = ⟪ρ z • v t z, gradient (fun z ↦ Real.log (ρ z)) z⟫_ℝ +
      Real.log (ρ z) * spatialDivergence (fun u' ↦ ρ u' • v t u') z at hsp
    have hl := (liouville_iff_inner_grad_log_eq_contractionRate (hρ_diff z) (hρ_pos z)
      (hv_diff z)).mp (hliouville z)
    rw [hsp, hliouville z, mul_zero, add_zero, real_inner_smul_left, hl]; ring
  simp_rw [← hdiv]
  exact hdiv0 (hlog_diff.smul (hρ_diff.smul hv_diff))
    (fun i ↦ by simpa [hu_eq, PiLp.smul_apply, smul_eq_mul] using hwi i)
    (fun i ↦ by simpa [← hu_eq] using hdw_i i)

end ZeroOrderPotential

/-! ### Second-order solution, complete dynamics, and lower bounds -/

section SecondOrderAndCoupling

variable {ι : Type*} [Fintype ι]

private lemma hasDerivAt_intervalIntegral_leibniz {F F' : ℝ → ℝ → ℝ} (a t : ℝ)
    (hF_cont : Continuous (Function.uncurry F)) (hF'_cont : Continuous (Function.uncurry F'))
    (hderiv : ∀ s τ, HasDerivAt (fun s' ↦ F s' τ) (F' s τ) s) :
    HasDerivAt (fun s ↦ ∫ τ in a..s, F s τ) (F t t + ∫ τ in a..t, F' t τ) t := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t 1).prod isCompact_uIcc).exists_bound_of_continuousOn
    (hF'_cont.comp (continuous_fst.prodMk continuous_snd)).continuousOn
  have hparam : HasDerivAt (fun s ↦ ∫ τ in a..t, F s τ) (∫ τ in a..t, F' t τ) t :=
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ C)
      (Metric.closedBall_mem_nhds t one_pos)
      (Eventually.of_forall fun s ↦ (hF_cont.comp ((continuous_const : Continuous fun _ : ℝ ↦
        s).prodMk continuous_id)).aestronglyMeasurable)
      ((hF_cont.comp ((continuous_const : Continuous fun _ : ℝ ↦ t).prodMk
        continuous_id)).intervalIntegrable a t)
      (hF'_cont.comp ((continuous_const : Continuous fun _ : ℝ ↦ t).prodMk
        continuous_id)).aestronglyMeasurable
      (by filter_upwards with τ hτ s hs using hC (s, τ) ⟨hs, Set.uIoc_subset_uIcc hτ⟩)
      (intervalIntegrable_const (μ := volume)) (by filter_upwards with τ _ s _ using hderiv s τ)).2
  let R : ℝ → ℝ := fun s ↦ (∫ τ in a..s, F s τ) - (∫ τ in a..t, F s τ) - (s - t) * F t t
  have hR_deriv : HasDerivAt R 0 t := by
    have hR_eq : ∀ s, R s = ∫ τ in t..s, (F s τ - F t t) := fun s ↦ by
      have hc : Continuous fun τ ↦ F s τ :=
        hF_cont.comp ((continuous_const : Continuous fun _ : ℝ ↦ s).prodMk continuous_id)
      have h1 := intervalIntegral.integral_interval_sub_left (μ := volume)
        (hc.intervalIntegrable a s) (hc.intervalIntegrable a t)
      have h3 := intervalIntegral.integral_sub (μ := volume)
        (hc.intervalIntegrable t s) (intervalIntegrable_const (c := F t t))
      dsimp only [R]; simp only [intervalIntegral.integral_const, smul_eq_mul] at h3; linarith
    rw [hasDerivAt_iff_isLittleO]; refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hF_cont.continuousAt (x := (t, t))) ε hε
    filter_upwards [Metric.ball_mem_nhds t hδ_pos] with s hs
    have hle : ∀ τ ∈ Set.uIoc t s, ‖F s τ - F t t‖ ≤ ε := fun τ hτ ↦ by
      have hs' : |s - t| < δ := by simpa [Real.dist_eq] using hs
      have hdist : dist (s, τ) (t, t) < δ := by
        rw [Prod.dist_eq, max_lt_iff]; refine ⟨hs, ?_⟩
        rw [Real.dist_eq, abs_sub_lt_iff]; rw [abs_sub_lt_iff] at hs'
        rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hτ) with ⟨_, _⟩ | ⟨_, _⟩ <;>
          constructor <;> linarith
      exact (hδ hdist).le
    rw [show R t = 0 by simp [R], sub_zero, smul_zero, sub_zero, hR_eq s]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hle).trans_eq
      (by rw [Real.norm_eq_abs, mul_comm])
  exact ((hparam.fun_add (((hasDerivAt_id' t).sub_const t).mul_const (F t t))).fun_add
    hR_deriv).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by dsimp only [R]; ring)
    |>.congr_deriv (by ring)

private lemma hasDerivAt_congMatrix {M : ℝ → Matrix ι ι ℝ} {Φ : ℝ → Matrix ι ι ℝ}
    (B : Matrix ι ι ℝ) {s : ℝ}
    (hΦ : ∀ i j, HasDerivAt (fun s' ↦ Φ s' i j) ((M s * Φ s) i j) s) (i j : ι) :
    HasDerivAt (fun s' ↦ (Φ s' * B * (Φ s')ᵀ) i j)
      ((M s * (Φ s * B * (Φ s)ᵀ) + (Φ s * B * (Φ s)ᵀ) * (M s)ᵀ) i j) s := by
  have hexp : ∀ s', (Φ s' * B * (Φ s')ᵀ) i j =
      ∑ k : ι, ∑ l : ι, Φ s' i k * B k l * Φ s' j l := fun s' ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  have hd : HasDerivAt (fun s' ↦ ∑ k : ι, ∑ l : ι, Φ s' i k * B k l * Φ s' j l)
      (∑ k : ι, ∑ l : ι, ((M s * Φ s) i k * B k l * Φ s j l +
        Φ s i k * B k l * (M s * Φ s) j l)) s :=
    HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun l _ ↦
      (((hΦ i k).mul_const (B k l)).mul (hΦ j l)).congr_deriv (by ring)
  have hswap : ∀ f : ι → ι → ι → ℝ, (∑ k, ∑ l, ∑ m, f k l m) = ∑ m, ∑ l, ∑ k, f k l m :=
    fun f ↦ by
      rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  have hrhs : (∑ k : ι, ∑ l : ι, ((M s * Φ s) i k * B k l * Φ s j l +
        Φ s i k * B k l * (M s * Φ s) j l)) =
      (M s * (Φ s * B * (Φ s)ᵀ) + (Φ s * B * (Φ s)ᵀ) * (M s)ᵀ) i j := by
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_add_distrib,
      Finset.sum_mul, Finset.mul_sum]
    rw [hswap (fun k l m ↦ M s i m * Φ s m k * B k l * Φ s j l),
      hswap (fun k l m ↦ Φ s i k * B k l * (M s j m * Φ s m l))]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  simpa only [hexp] using hrhs ▸ hd

/-- Material derivative of `A` along a characteristic curve equals `d/ds A(s, Y(s))`, and
Duhamel characteristic formula (`eq:H2-solution`) solves `dA/dt = M̃ A + A M̃ᵀ + R_A`. -/
theorem matrixMaterialDeriv_and_h2_characteristic_solution [DecidableEq ι]
    (Mtilde RA : ℝ → Matrix ι ι ℝ) (Φtilde : ℝ → ℝ → Matrix ι ι ℝ) (A₀ : Matrix ι ι ℝ) :
    (∀ {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
        {A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ} {Y : ℝ → EuclideanSpace ℝ ι} {t : ℝ},
        (∀ i j, DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ ι ↦ A p.1 p.2 i j) (t, Y t)) →
        HasDerivAt Y (v t (Y t)) t → ∀ i j,
        HasDerivAt (fun s ↦ A s (Y s) i j) (matrixMaterialDeriv v A t (Y t) i j) t) ∧
      (Continuous Mtilde → Continuous RA → Continuous (Function.uncurry Φtilde) →
        (∀ τ, Φtilde τ τ = 1) →
        (∀ s τ i j, HasDerivAt (fun s' ↦ Φtilde s' τ i j) ((Mtilde s * Φtilde s τ) i j) s) →
        let Achar : ℝ → Matrix ι ι ℝ := fun t ↦
          Φtilde t 0 * A₀ * (Φtilde t 0)ᵀ +
            Matrix.of fun i j ↦ ∫ τ in (0 : ℝ)..t, (Φtilde t τ * RA τ * (Φtilde t τ)ᵀ) i j
        Achar 0 = A₀ ∧ ∀ t i j, HasDerivAt (fun s ↦ Achar s i j)
          ((Mtilde t * Achar t + Achar t * (Mtilde t)ᵀ + RA t) i j) t) := by
  refine ⟨fun {v A Y t} hA hY i j ↦ ?_, fun hM_cont hR_cont hΦ_cont hΦ_id hΦ_ode ↦ ?_⟩
  · rw [matrixMaterialDeriv_apply, materialDeriv_apply]
    exact hasDerivAt_curve (F := fun s z ↦ A s z i j) (hA i j) hY
  · intro Achar; refine ⟨by ext i j; simp [Achar, hΦ_id 0], fun t i j ↦ ?_⟩
    have hcont_B : Continuous (fun p : ℝ × ℝ ↦ Φtilde p.1 p.2 * RA p.2 * (Φtilde p.1 p.2)ᵀ) :=
      (hΦ_cont.matrix_mul (hR_cont.comp continuous_snd)).matrix_mul hΦ_cont.matrix_transpose
    have hsum := (hasDerivAt_congMatrix A₀ (fun a b ↦ hΦ_ode t 0 a b) i j).fun_add
      (hasDerivAt_intervalIntegral_leibniz 0 t
        (show Continuous (Function.uncurry fun s τ ↦ (Φtilde s τ * RA τ * (Φtilde s τ)ᵀ) i j) from
          hcont_B.matrix_elem i j)
        (show Continuous (Function.uncurry fun s τ ↦
            (Mtilde s * (Φtilde s τ * RA τ * (Φtilde s τ)ᵀ) +
              (Φtilde s τ * RA τ * (Φtilde s τ)ᵀ) * (Mtilde s)ᵀ) i j) from
          (((hM_cont.comp continuous_fst).matrix_mul hcont_B).add
            (hcont_B.matrix_mul (hM_cont.comp continuous_fst).matrix_transpose)).matrix_elem i j)
        (fun s τ ↦ hasDerivAt_congMatrix (RA τ) (fun a b ↦ hΦ_ode s τ a b) i j))
    let B : ℝ → Matrix ι ι ℝ := fun τ ↦ Φtilde t τ * RA τ * (Φtilde t τ)ᵀ
    have hint : ∀ a b, IntervalIntegrable (fun τ ↦ B τ a b) volume 0 t := fun a b ↦
      ((hcont_B.comp ((continuous_const : Continuous fun _ : ℝ ↦ t).prodMk
        continuous_id)).matrix_elem a b).intervalIntegrable 0 t
    have hL : ∀ k, IntervalIntegrable (fun τ ↦ Mtilde t i k * B τ k j) volume 0 t :=
      fun k ↦ (hint k j).const_mul _
    have hR : ∀ k, IntervalIntegrable (fun τ ↦ B τ i k * Mtilde t j k) volume 0 t :=
      fun k ↦ (hint i k).mul_const _
    have h_int_eq : (∫ τ in (0 : ℝ)..t, (Mtilde t * B τ + B τ * (Mtilde t)ᵀ) i j) =
        (Mtilde t * (Matrix.of fun a b ↦ ∫ τ in (0 : ℝ)..t, B τ a b) +
          (Matrix.of fun a b ↦ ∫ τ in (0 : ℝ)..t, B τ a b) * (Mtilde t)ᵀ) i j := by
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      change (∫ τ in (0 : ℝ)..t, (∑ k, Mtilde t i k * B τ k j) + ∑ k, B τ i k * Mtilde t j k) = _
      rw [intervalIntegral.integral_add
          ((by funext τ; simp [Finset.sum_apply] :
            (∑ k, fun τ ↦ Mtilde t i k * B τ k j) = fun τ ↦ ∑ k, Mtilde t i k * B τ k j) ▸
            IntervalIntegrable.sum Finset.univ fun k _ ↦ hL k)
          ((by funext τ; simp [Finset.sum_apply] :
            (∑ k, fun τ ↦ B τ i k * Mtilde t j k) = fun τ ↦ ∑ k, B τ i k * Mtilde t j k) ▸
            IntervalIntegrable.sum Finset.univ fun k _ ↦ hR k),
        intervalIntegral.integral_finsetSum (f := fun k τ ↦ Mtilde t i k * B τ k j) fun k _ ↦ hL k,
        intervalIntegral.integral_finsetSum (f := fun k τ ↦ B τ i k * Mtilde t j k) fun k _ ↦ hR k]
      simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
    change HasDerivAt (fun s ↦ Achar s i j) _ t at hsum
    rw [show (∫ τ in (0 : ℝ)..t, (Mtilde t * (Φtilde t τ * RA τ * (Φtilde t τ)ᵀ) +
        (Φtilde t τ * RA τ * (Φtilde t τ)ᵀ) * (Mtilde t)ᵀ) i j) =
        (∫ τ in (0 : ℝ)..t, (Mtilde t * B τ + B τ * (Mtilde t)ᵀ) i j) from rfl,
      h_int_eq, hΦ_id t, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at hsum
    refine hsum.congr_deriv ?_
    simp only [Achar, B, Matrix.add_apply, Matrix.mul_add, Matrix.add_mul]; ring

/-- **Base/fibre contact equations & constraint (`eq:complete-base`, `eq:complete-fibre`,
`eq:constraint-quadratic`, `eq:drift-zero-fibre`)**. -/
theorem quadContactPotential_gradients_and_constraint [DecidableEq ι]
    {H₀ : ℝ → EuclideanSpace ℝ ι → ℝ} {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ} {t : ℝ} {y : EuclideanSpace ℝ ι}
    (hAsym : (A t y).IsSymm) (φ : EuclideanSpace ℝ ι) :
    (gradient (fun ψ ↦ quadContactPotential H₀ v A t y ψ) φ = charVelocity v A t y φ ∧
      gradient (fun ψ ↦ quadContactPotential H₀ v A t y ψ) 0 = v t y ∧
      constraintOp (quadContactPotential H₀ v A) t y φ =
        (1 / 2 : ℝ) * ⟪φ, (A t y).toEuclideanLin φ⟫_ℝ - H₀ t y) ∧
      (DifferentiableAt ℝ (H₀ t) y → DifferentiableAt ℝ (v t) y →
        (∀ j k, DifferentiableAt ℝ (fun z ↦ A t z j k) y) → ∀ i : ι,
        (gradient (fun z ↦ quadContactPotential H₀ v A t z φ) y) i =
          gradient (H₀ t) y i + ∑ j : ι, driftJacobian v t y j i * φ j +
            (1 / 2 : ℝ) * ∑ j : ι, ∑ k : ι, φ j * φ k * gradient (fun z ↦ A t z j k) y i) := by
  have hgrad_φ : ∀ ψ, gradient (fun w ↦ quadContactPotential H₀ v A t y w) ψ =
      charVelocity v A t y ψ := fun ψ ↦ by
    have hfun : (fun w ↦ quadContactPotential H₀ v A t y w) =
        fun w ↦ (H₀ t y + ⟪v t y, w⟫_ℝ) + (1 / 2 : ℝ) * ⟪w, (A t y).toEuclideanLin w⟫_ℝ :=
      funext fun w ↦ quadContactPotential_apply ..
    have hlin : DifferentiableAt ℝ (fun w ↦ ⟪v t y, w⟫_ℝ) ψ :=
      (differentiableAt_const (v t y)).inner ℝ differentiableAt_id
    have h2 : DifferentiableAt ℝ (fun w ↦ (1 / 2 : ℝ) * ⟪w, (A t y).toEuclideanLin w⟫_ℝ) ψ :=
      (differentiableAt_id.inner ℝ ((Matrix.toEuclideanCLM (𝕜 := ℝ)
        (A t y)).differentiableAt.congr_of_eventuallyEq (Eventually.of_forall fun w ↦
          (Matrix.toEuclideanCLM_apply (𝕜 := ℝ) _ w).symm))).const_mul _
    rw [hfun, grad_add_at ((differentiableAt_const _).fun_add hlin) h2,
      grad_add_at (differentiableAt_const _) hlin, grad_inner_const,
      (gradient_drift_and_quadForm (v := fun _ _ ↦ 0) (t := t) (y := y)
        (differentiableAt_const (0 : EuclideanSpace ℝ ι)) hAsym ψ).2, charVelocity_apply]
    simp [gradient]
  have hcon : constraintOp (quadContactPotential H₀ v A) t y φ =
      (1 / 2 : ℝ) * ⟪φ, (A t y).toEuclideanLin φ⟫_ℝ - H₀ t y := by
    rw [constraintOp_def, hgrad_φ φ, charVelocity_apply, quadContactPotential_apply,
      inner_add_right, real_inner_comm φ (v t y)]; ring
  refine ⟨⟨hgrad_φ φ, by rw [hgrad_φ 0, charVelocity_apply, map_zero, add_zero], hcon⟩,
    fun hH₀ hv hA i ↦ ?_⟩
  have hfun_y : (fun z ↦ quadContactPotential H₀ v A t z φ) =
      fun z ↦ (H₀ t z + ⟪v t z, φ⟫_ℝ) + (1 / 2 : ℝ) * ∑ j : ι, ∑ k : ι, φ j * φ k * A t z j k :=
    funext fun z ↦ by rw [quadContactPotential_apply, inner_mat_self]
  have h3 : DifferentiableAt ℝ (fun z ↦ (1 / 2 : ℝ) * ∑ j : ι, ∑ k : ι, φ j * φ k * A t z j k) y :=
    (DifferentiableAt.fun_sum fun j _ ↦ DifferentiableAt.fun_sum fun k _ ↦
      (hA j k).const_mul _).const_mul (1 / 2 : ℝ)
  have hgrad3 : gradient (fun z ↦ (1 / 2 : ℝ) * ∑ j : ι, ∑ k : ι, φ j * φ k * A t z j k) y =
      (1 / 2 : ℝ) • ∑ j : ι, ∑ k : ι, (φ j * φ k) • gradient (fun z ↦ A t z j k) y := by
    rw [grad_smul_at (DifferentiableAt.fun_sum fun j _ ↦ DifferentiableAt.fun_sum fun k _ ↦
        (hA j k).const_mul _),
      grad_sum_at _ fun j _ ↦ DifferentiableAt.fun_sum fun k _ ↦ (hA j k).const_mul _]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [grad_sum_at _ fun k _ ↦ (hA j k).const_mul _]
    exact Finset.sum_congr rfl fun k _ ↦ grad_smul_at (hA j k)
  rw [hfun_y, grad_add_at (hH₀.fun_add (hv.inner ℝ (differentiableAt_const φ))) h3,
    grad_add_at hH₀ (hv.inner ℝ (differentiableAt_const φ)),
    (gradient_drift_and_quadForm hv hAsym φ).1, hgrad3]
  simp only [PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]

/-- **Effective stochastic coupling lower bound (`eq:A-xi-lower-bound`)** and fluctuation budget
conservation (`rmk:fluctuation-budget`). -/
theorem stochasticCoupling_lower_bound_and_conservation [DecidableEq ι]
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ) :
    (∀ {t : ℝ} {y φ : EuclideanSpace ℝ ι} {C_ε φ_max : ℝ}, 0 < C_ε →
      C_ε = (1 / 2 : ℝ) * ⟪φ, (A t y).toEuclideanLin φ⟫_ℝ → ‖φ‖ ≤ φ_max →
      0 < φ_max ∧ 0 < 2 * C_ε / φ_max ∧ 2 * C_ε / φ_max ≤ ‖stochasticCoupling A t y φ‖ ∧
        0 < 2 * C_ε / φ_max ^ 2 ∧
          2 * C_ε / φ_max ^ 2 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A t y)‖) ∧
      (∀ {H₀ : ℝ → EuclideanSpace ℝ ι → ℝ} {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
        {y φ : ℝ → EuclideanSpace ℝ ι} {t : ℝ},
        ContDiffAt ℝ 2 (fun q : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          quadContactPotential H₀ v A q.1 q.2.1 q.2.2) (t, y t, φ t) →
        DifferentiableAt ℝ (Function.uncurry H₀) (t, y t) → (∀ s z, (A s z).IsSymm) →
        (A t (y t)).toEuclideanLin (gradient (H₀ t) (y t)) = 0 →
        materialDeriv v H₀ t (y t) = 0 →
        HasDerivAt y (charVelocity v A t (y t) (φ t)) t →
        HasDerivAt φ (-gradient (fun z ↦ quadContactPotential H₀ v A t z (φ t)) (y t)) t →
        (constraintOp (fun s z w ↦ deriv (fun s' ↦ quadContactPotential H₀ v A s' z w) s)
            t (y t) (φ t) +
          contactPoissonBracket (constraintOp (quadContactPotential H₀ v A))
            (quadContactPotential H₀ v A) t (y t) (φ t) = 0) →
        ⟪stochasticCoupling A t (y t) (φ t), gradient (H₀ t) (y t)⟫_ℝ = 0 ∧
          HasDerivAt (fun s ↦ H₀ s (y s)) 0 t ∧
          HasDerivAt (fun s ↦ constraintOp (quadContactPotential H₀ v A) s (y s) (φ s)) 0 t ∧
          HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ⟪φ s, (A s (y s)).toEuclideanLin (φ s)⟫_ℝ) 0 t) := by
  refine ⟨fun {t y φ C_ε φ_max} hC_pos hC_eq hφ_le ↦ ?_,
    fun {H₀ v y φ t} hH_smooth hH₀_diff hAsym hdeg htrans hy_ode hφ_ode hmaster ↦ ?_⟩
  · have hφ_ne : φ ≠ 0 := by rintro rfl; simp only [inner_zero_left, mul_zero] at hC_eq; linarith
    have hφ_max_pos := lt_of_lt_of_le (norm_pos_iff.mpr hφ_ne) hφ_le
    have h1 : 2 * C_ε ≤ φ_max * ‖stochasticCoupling A t y φ‖ := by
      calc 2 * C_ε = ⟪φ, stochasticCoupling A t y φ⟫_ℝ := by
            rw [stochasticCoupling_apply, hC_eq]; ring
        _ ≤ ‖φ‖ * ‖stochasticCoupling A t y φ‖ := real_inner_le_norm _ _
        _ ≤ φ_max * ‖stochasticCoupling A t y φ‖ := mul_le_mul_of_nonneg_right hφ_le (norm_nonneg _)
    have h2 : ‖stochasticCoupling A t y φ‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A t y)‖ * φ_max := by
      calc ‖stochasticCoupling A t y φ‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A t y) φ‖ := by
            rw [stochasticCoupling_apply, Matrix.toEuclideanCLM_apply]
        _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A t y)‖ * ‖φ‖ :=
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (A t y)).le_opNorm φ
        _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A t y)‖ * φ_max :=
            mul_le_mul_of_nonneg_left hφ_le (norm_nonneg _)
    have hA_ge : 2 * C_ε / φ_max ^ 2 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A t y)‖ := by
      rw [div_le_iff₀ (pow_pos hφ_max_pos 2)]
      calc 2 * C_ε ≤ φ_max * ‖stochasticCoupling A t y φ‖ := h1
        _ ≤ φ_max * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A t y)‖ * φ_max) :=
            mul_le_mul_of_nonneg_left h2 hφ_max_pos.le
        _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A t y)‖ * φ_max ^ 2 := by ring
    exact ⟨hφ_max_pos, div_pos (by linarith) hφ_max_pos, (div_le_iff₀' hφ_max_pos).mpr h1,
      div_pos (by linarith) (pow_pos hφ_max_pos 2), hA_ge⟩
  · have horth : ⟪stochasticCoupling A t (y t) (φ t), gradient (H₀ t) (y t)⟫_ℝ = 0 := by
      rw [stochasticCoupling_apply, real_inner_comm, ← inner_lin_symm (hAsym t (y t)),
        hdeg, inner_zero_right]
    have hH₀_deriv : HasDerivAt (fun s ↦ H₀ s (y s)) 0 t :=
      (hasDerivAt_curve hH₀_diff hy_ode).congr_deriv <| by
        rw [charVelocity_apply, inner_add_left,
          show ⟪(A t (y t)).toEuclideanLin (φ t), gradient (H₀ t) (y t)⟫_ℝ = 0 by
            rwa [← stochasticCoupling_apply],
          add_zero, ← materialDeriv_apply, htrans]
    have hy_grad : HasDerivAt y
        (gradient (fun w ↦ quadContactPotential H₀ v A t (y t) w) (φ t)) t := by
      rwa [(quadContactPotential_gradients_and_constraint (hAsym t (y t)) (φ t)).1.1]
    have hcon_deriv : HasDerivAt
        (fun s ↦ constraintOp (quadContactPotential H₀ v A) s (y s) (φ s)) 0 t := by
      have hc := constraintOp_deriv_along_contact hH_smooth hy_grad hφ_ode
      rwa [hmaster] at hc
    have hquad_deriv : HasDerivAt
        (fun s ↦ (1 / 2 : ℝ) * ⟪φ s, (A s (y s)).toEuclideanLin (φ s)⟫_ℝ) 0 t := by
      rw [show (fun s ↦ (1 / 2 : ℝ) * ⟪φ s, (A s (y s)).toEuclideanLin (φ s)⟫_ℝ) =
          fun s ↦ constraintOp (quadContactPotential H₀ v A) s (y s) (φ s) + H₀ s (y s) from
        funext fun s ↦ by
          rw [(quadContactPotential_gradients_and_constraint (hAsym s (y s)) (φ s)).1.2.2]; ring]
      simpa using hcon_deriv.fun_add hH₀_deriv
    exact ⟨horth, hH₀_deriv, hcon_deriv, hquad_deriv⟩

end SecondOrderAndCoupling

end Papers.arxiv_2609_19679
