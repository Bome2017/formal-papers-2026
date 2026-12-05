module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pragnya Das, "Piecewise Linear Functions and
   Neural Network Expressivity via Discriminantal Arrangements", arXiv:2604.02480,
   https://arxiv.org/abs/2604.02480. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2604_02480.ExpressivityLimitation
public import Papers.arxiv_2604_02480.NeuralNetworkCounterexamples

import PaperLib.Topology.PL.Lattice

/-!
# Strict Expressivity Reduction and Dimensional Collapse

Formalization of Section 6.6 (`lines 809–842`) of Pragnya Das, *Piecewise Linear Functions and
Neural Network Expressivity via Discriminantal Arrangements* (`arXiv:2604.02480`), proving:

1. Unconditional strict expressivity reduction (`lines 813–817`) for both ReLU and maxout neural
   networks whenever `k < n`: any finite hyperplane arrangement `A` in `ℝ^n` admits an unrestricted
   1-hidden-layer ReLU (or maxout) network whose CPWL output cannot be computed by any
   `A`-conforming network.
2. Sharpness counterexamples on `braidThreeArr` (`IsDiscriminantalArrangement 3 2 braidThreeArr`)
   refuting the verbatim Dimensional Collapse Corollary (`lines 823–827`): conforming ReLU and
   maxout networks span subspaces of dimension at least `8`, strictly exceeding
   `\sum_{i=0}^2 \binom{3}{i} = 7`.
3. Repaired Dimensional Collapse Corollaries (`lines 823–831`) for both ReLU and maxout networks
   under full chamber indicator spanning and independent-support set-function containment,
   contrasted with the ambient `2 ^ n`-dimensional set-function space.

## Main declarations

- **Unconditional strict expressivity reduction (`lines 813–817`)**:
  - `Papers.arxiv_2604_02480.strict_expressivity_reduction_relu`,
    `Papers.arxiv_2604_02480.strict_expressivity_reduction_maxout`.
- **Conforming network function subspaces and `braidThreeArr` lower bounds (`lines 823–837`)**:
  - `Papers.arxiv_2604_02480.conformingReLUFunSubmodule`,
    `Papers.arxiv_2604_02480.mem_conformingReLUFunSubmodule_iff`,
    `Papers.arxiv_2604_02480.conformingReLUFunSubmodule_le_arrangementCPWLSubmodule`,
    `Papers.arxiv_2604_02480.conformingMaxoutFunSubmodule`,
    `Papers.arxiv_2604_02480.mem_conformingMaxoutFunSubmodule_iff`,
    `Papers.arxiv_2604_02480.conformingMaxoutFunSubmodule_le_arrangementCPWLSubmodule`,
    `Papers.arxiv_2604_02480.finrank_finset_fun_eq_two_pow`,
    `Papers.arxiv_2604_02480.eight_le_finrank_conformingReLUFunSubmodule_braidThreeArr`,
    `Papers.arxiv_2604_02480.finrank_conformingReLUFunSubmodule_braidThreeArr_gt_bound`,
    `Papers.arxiv_2604_02480.eight_le_finrank_conformingMaxoutFunSubmodule_braidThreeArr`,
    `Papers.arxiv_2604_02480.finrank_conformingMaxoutFunSubmodule_braidThreeArr_gt_bound`.
- **Repaired dimensional collapse (`lines 823–831`)**:
  - `Papers.arxiv_2604_02480.finrank_conformingReLUFunSubmodule_le`,
    `Papers.arxiv_2604_02480.finrank_conformingMaxoutFunSubmodule_le`.

## Source correspondence

In `main.tex`:

- Section 6.6 (`lines 813–821`): `strict_expressivity_reduction_relu`,
  `strict_expressivity_reduction_maxout`.
- Section 6.6 (`lines 823–837`): `conformingReLUFunSubmodule`, `conformingMaxoutFunSubmodule`,
  `finrank_finset_fun_eq_two_pow`, `eight_le_finrank_conformingReLUFunSubmodule_braidThreeArr`,
  `finrank_conformingReLUFunSubmodule_braidThreeArr_gt_bound`,
  `eight_le_finrank_conformingMaxoutFunSubmodule_braidThreeArr`,
  `finrank_conformingMaxoutFunSubmodule_braidThreeArr_gt_bound`,
  `finrank_conformingReLUFunSubmodule_le`, `finrank_conformingMaxoutFunSubmodule_le`.

## Formalization Notes

- **Dimensional collapse (`lines 823–831`)**: On `braidThreeArr` (`A(3, 2)`), conforming ReLU
  and maxout networks span subspaces of dimension at least `8 > 7 = \sum_{i=0}^2 \binom{3}{i}`
  (`finrank_conformingReLUFunSubmodule_braidThreeArr_gt_bound`,
  `finrank_conformingMaxoutFunSubmodule_braidThreeArr_gt_bound`). Under full chamber indicator
  spanning and independent-support containment (`hmaps`, `hspan`), the polynomial upper bound
  `\dim(V) \le \sum_{i=0}^k \binom{n}{i}` holds (`finrank_conformingReLUFunSubmodule_le`,
  `finrank_conformingMaxoutFunSubmodule_le`). Unconditional strict expressivity reduction
  (`strict_expressivity_reduction_relu`, `strict_expressivity_reduction_maxout`) holds for every
  finite arrangement whenever `k < n`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2604_02480

/-! ### 1. Unconditional Strict Expressivity Reduction (`lines 813–821`) -/

section StrictExpressivityReduction

private lemma exists_avoiding_proper_hyperplanes {ι : Type*} [Finite ι] {n : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) :
    ∃ x₀ : Fin n → ℝ, ∀ i : ι, (A i).1 ≠ 0 → HyperplaneArrangement.eval (A i) x₀ ≠ 0 := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have haux : ∀ s : Finset ι,
      ∃ x : Fin n → ℝ, ∀ i ∈ s, (A i).1 ≠ 0 → HyperplaneArrangement.eval (A i) x ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
    | @insert a s ha ih =>
      obtain ⟨x, hx⟩ := ih
      by_cases ha0 : (A a).1 = 0
      · exact ⟨x, fun i hi hni ↦ (Finset.mem_insert.mp hi).elim
          (fun h ↦ (hni (h ▸ ha0)).elim) fun his ↦ hx i his hni⟩
      · obtain ⟨w, hw⟩ : ∃ w : Fin n → ℝ, (A a).1 w ≠ 0 :=
          by_contra fun h ↦ ha0 (LinearMap.ext (by simpa using h))
        let bad : Finset ℝ :=
          (insert a s).image fun i ↦ -HyperplaneArrangement.eval (A i) x / (A i).1 w
        obtain ⟨t, -, ht⟩ := Set.Infinite.exists_notMem_finset Set.infinite_univ bad
        refine ⟨x + t • w, fun i hi hni ↦ ?_⟩
        rw [HyperplaneArrangement.eval_add_smul]
        by_cases hiw : (A i).1 w = 0
        · rcases Finset.mem_insert.mp hi with rfl | his
          · exact (hw hiw).elim
          · rw [hiw, mul_zero, add_zero]; exact hx i his hni
        · exact fun hz ↦
            ht (Finset.mem_image.mpr ⟨i, hi, ((eq_div_iff hiw).mpr (by linarith)).symm⟩)
  obtain ⟨x, hx⟩ := haux Finset.univ
  exact ⟨x, fun i ↦ hx i (Finset.mem_univ i)⟩

private lemma exists_fullDim_ball_face {ι : Type*} [Finite ι] {n : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) :
    ∃ (x₀ : Fin n → ℝ) (r : ℝ) (F : HyperplaneArrangement.FaceOfDim A n),
      0 < r ∧ Metric.ball x₀ r ⊆ F.1.1 := by
  classical
  obtain ⟨x₀, hx₀⟩ := exists_avoiding_proper_hyperplanes A
  let face := HyperplaneArrangement.faceAt A x₀
  have hopen : IsOpen face.1 := by
    have hset : face.1 = ⋂ i : ι, {y : Fin n → ℝ |
        SignType.sign (HyperplaneArrangement.eval (A i) y) =
          SignType.sign (HyperplaneArrangement.eval (A i) x₀)} := by
      ext y
      simp only [face, HyperplaneArrangement.coe_faceAt, HyperplaneArrangement.mem_faceOfPoint_iff,
        funext_iff, HyperplaneArrangement.signVector_apply, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [hset]
    refine isOpen_iInter_of_finite fun i ↦ ?_
    by_cases hi0 : (A i).1 = 0
    · have huniv : {y : Fin n → ℝ | SignType.sign (HyperplaneArrangement.eval (A i) y) =
          SignType.sign (HyperplaneArrangement.eval (A i) x₀)} = Set.univ := by
        ext y; simp [HyperplaneArrangement.eval_def, hi0]
      exact huniv ▸ isOpen_univ
    · have hcont : Continuous (fun y : Fin n → ℝ ↦ HyperplaneArrangement.eval (A i) y) :=
        (A i).1.continuous_of_finiteDimensional.sub continuous_const
      rcases lt_or_gt_of_ne (hx₀ i hi0) with hneg | hpos
      · have heq : {y : Fin n → ℝ | SignType.sign (HyperplaneArrangement.eval (A i) y) =
            SignType.sign (HyperplaneArrangement.eval (A i) x₀)} =
            {y | HyperplaneArrangement.eval (A i) y < 0} := by
          ext y; simp [sign_eq_neg_one_iff.mpr hneg, sign_eq_neg_one_iff]
        exact heq ▸ isOpen_lt hcont continuous_const
      · have heq : {y : Fin n → ℝ | SignType.sign (HyperplaneArrangement.eval (A i) y) =
            SignType.sign (HyperplaneArrangement.eval (A i) x₀)} =
            {y | 0 < HyperplaneArrangement.eval (A i) y} := by
          ext y; simp [sign_eq_one_iff.mpr hpos, sign_eq_one_iff]
        exact heq ▸ isOpen_lt continuous_const hcont
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x₀
    (HyperplaneArrangement.self_mem_faceOfPoint A x₀)
  have hdim : HyperplaneArrangement.faceDim face.1 = n := by
    refine le_antisymm
      (by simpa [Module.finrank_fin_fun] using HyperplaneArrangement.faceDim_le_finrank face.1) ?_
    have hbox : (fun w : Fin n → ℝ ↦ x₀ + (LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) w) ''
        Set.pi Set.univ (fun _ ↦ Set.Ioo (-(r / 2)) (r / 2)) ⊆ face.1 := by
      rintro _ ⟨w, hw, rfl⟩
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦
        (abs_lt.mpr (hw i (Set.mem_univ i))).le) (half_lt_self hr)
    exact HyperplaneArrangement.le_faceDim_of_translate_openBox Function.injective_id x₀
      (fun _ ↦ by linarith) hbox
  exact ⟨x₀, r, ⟨face, hdim⟩, hr, hball⟩

private lemma hinge_not_arrangementCompatible {ι : Type*} {n : ℕ} (hn : 0 < n)
    {A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ} {x₀ : Fin n → ℝ} {r : ℝ} (hr : 0 < r)
    {F : HyperplaneArrangement.FaceOfDim A n} (hball : Metric.ball x₀ r ⊆ F.1.1) :
    ¬ IsArrangementCompatible A (fun x ↦ max 0 (x ⟨0, hn⟩ - x₀ ⟨0, hn⟩)) := by
  intro hcomp
  obtain ⟨g, hg⟩ := ((isArrangementCompatible_iff A _).mp hcomp).2 F
  let i₀ : Fin n := ⟨0, hn⟩
  let step : Fin n → ℝ := (r / 2) • Pi.single i₀ (1 : ℝ)
  let xp : Fin n → ℝ := x₀ + step
  let xm : Fin n → ℝ := x₀ - step
  have hnorm : ‖step‖ < r := by
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_)
      (half_lt_self hr)
    simp only [step, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs <;> simp [abs_of_pos hr, (half_pos hr).le]
  have hxp_mem : xp ∈ F.1.1 := hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hnorm)
  have hxm_mem : xm ∈ F.1.1 := hball (by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hnorm)
  have hg0 : g x₀ = 0 := by simpa [i₀] using (hg (hball (Metric.mem_ball_self hr))).symm
  have hgp : g xp = r / 2 := by
    have hev := (hg hxp_mem).symm
    have hcoord : xp i₀ - x₀ i₀ = r / 2 := by simp [xp, step]
    dsimp only at hev; rw [hcoord, max_eq_right (half_pos hr).le] at hev; exact hev
  have hgm : g xm = 0 := by
    have hev := (hg hxm_mem).symm
    have hcoord : xm i₀ - x₀ i₀ = -(r / 2) := by simp [xm, step]
    dsimp only at hev; rw [hcoord, max_eq_left (by linarith)] at hev; exact hev
  have hxm_add : xm + step = x₀ := sub_add_cancel x₀ step
  have hv1 := g.map_vadd x₀ step
  have hv2 := g.map_vadd xm step
  simp only [vadd_eq_add] at hv1 hv2
  rw [add_comm step x₀] at hv1
  rw [add_comm step xm, hxm_add] at hv2
  have hv1' : g xp = g.contLinear step + g x₀ := hv1
  linarith [hg0, hgp, hgm, hv1', hv2]

/-- Unconditional Theorem (Strict expressivity reduction, `lines 813–817`, ReLU): for any finite
hyperplane arrangement `A` in `ℝ^n` (in particular any `A(n, k)` with `k < n`), there exists an
unrestricted ReLU network computing a CPWL function that cannot be represented by any `A`-conforming
ReLU network. -/
theorem strict_expressivity_reduction_relu {ι : Type*} [Finite ι] {n k : ℕ} (hkn : k < n)
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) :
    ∃ net : ReLUNetwork n 1, TauCeti.IsPiecewiseAffineOn (fun x ↦ net.eval x 0) Set.univ ∧
      ¬ ∃ conf : ReLUNetwork n 1, IsConformingReLUNetwork A conf ∧
        (fun x ↦ conf.eval x 0) = (fun x ↦ net.eval x 0) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le k) hkn
  obtain ⟨x₀, r, F, hr, hball⟩ := exists_fullDim_ball_face A
  let i₀ : Fin n := ⟨0, hn⟩
  let L₁ : (Fin n → ℝ) →ᴬ[ℝ] (Fin 1 → ℝ) :=
    (ContinuousLinearMap.smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i₀)
      (fun _ : Fin 1 ↦ (1 : ℝ))).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (Fin n → ℝ) (fun _ ↦ x₀ i₀)
  let net : ReLUNetwork n 1 :=
    .compReLU (.affine L₁) (ContinuousLinearMap.id ℝ (Fin 1 → ℝ)).toContinuousAffineMap
  have heval : (fun x ↦ net.eval x 0) = (fun x ↦ max 0 (x i₀ - x₀ i₀)) := by
    ext x
    rw [ReLUNetwork.eval_compReLU, ReLUNetwork.eval_affine]
    simp [L₁]
  refine ⟨net, (ReLUNetwork.isPiecewiseAffineOn_eval net).eval 0, ?_⟩
  rintro ⟨conf, hconf, heq⟩
  have hcomp : IsArrangementCompatible A (fun x ↦ max 0 (x i₀ - x₀ i₀)) := by
    rw [← heval, ← heq]
    exact (mem_arrangementCPWLSubmodule_iff A _).mp
      (ReLUNetwork.eval_mem_arrangementCPWLSubmodule hconf 0)
  exact hinge_not_arrangementCompatible hn hr hball hcomp

/-- Unconditional Theorem (Strict expressivity reduction, `lines 813–817`, Maxout): for any finite
hyperplane arrangement `A` in `ℝ^n` (in particular any `A(n, k)` with `k < n`), there exists an
unrestricted maxout network computing a CPWL function that cannot be represented by any
`A`-conforming maxout network. -/
theorem strict_expressivity_reduction_maxout {ι : Type*} [Finite ι] {n k : ℕ} (hkn : k < n)
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) :
    ∃ net : MaxoutNetwork n 1, TauCeti.IsPiecewiseAffineOn (fun x ↦ net.eval x 0) Set.univ ∧
      ¬ ∃ conf : MaxoutNetwork n 1, IsConformingMaxoutNetwork A conf ∧
        (fun x ↦ conf.eval x 0) = (fun x ↦ net.eval x 0) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le k) hkn
  obtain ⟨x₀, r, F, hr, hball⟩ := exists_fullDim_ball_face A
  let i₀ : Fin n := ⟨0, hn⟩
  let u₁ : (Fin n → ℝ) →ᴬ[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i₀).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (Fin n → ℝ) (x₀ i₀)
  let units : Fin 1 → Fin 2 → (Fin n → ℝ) →ᴬ[ℝ] ℝ := fun _ r ↦ if r = 0 then 0 else u₁
  let net : MaxoutNetwork n 1 :=
    .compMaxout (.affine (ContinuousLinearMap.id ℝ (Fin n → ℝ)).toContinuousAffineMap) units
  have heval : (fun x ↦ net.eval x 0) = (fun x ↦ max 0 (x i₀ - x₀ i₀)) := by
    ext x
    rw [MaxoutNetwork.eval_compMaxout]
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun r _ ↦ ?_) ?_
    · fin_cases r
      · simp [units]
      · simp [units, u₁]
    · exact max_le (by simp [units]) (by simp [units, u₁])
  refine ⟨net, (MaxoutNetwork.isPiecewiseAffineOn_eval net).eval 0, ?_⟩
  rintro ⟨conf, hconf, heq⟩
  have hcomp : IsArrangementCompatible A (fun x ↦ max 0 (x i₀ - x₀ i₀)) := by
    rw [← heval, ← heq]
    exact (mem_arrangementCPWLSubmodule_iff A _).mp
      (MaxoutNetwork.eval_mem_arrangementCPWLSubmodule hconf 0)
  exact hinge_not_arrangementCompatible hn hr hball hcomp

end StrictExpressivityReduction

/-! ### 2. Conforming Network Submodules and Dimensional Collapse (`lines 823–837`) -/

section DimensionalCollapse

/-- The `ℝ`-submodule spanned by scalar functions representable by `A`-conforming `ReLUNetwork`s.
-/
def conformingReLUFunSubmodule {ι : Type*} {n : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) : Submodule ℝ ((Fin n → ℝ) → ℝ) :=
  Submodule.span ℝ {f | ∃ net : ReLUNetwork n 1,
    IsConformingReLUNetwork A net ∧ f = fun x ↦ net.eval x 0}

lemma conformingReLUFunSubmodule_def {ι : Type*} {n : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) :
    conformingReLUFunSubmodule A = Submodule.span ℝ {f | ∃ net : ReLUNetwork n 1,
      IsConformingReLUNetwork A net ∧ f = fun x ↦ net.eval x 0} :=
  rfl

lemma mem_conformingReLUFunSubmodule_of_net {ι : Type*} {n : ℕ}
    {A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ} {net : ReLUNetwork n 1}
    (hnet : IsConformingReLUNetwork A net) :
    (fun x ↦ net.eval x 0) ∈ conformingReLUFunSubmodule A :=
  Submodule.subset_span ⟨net, hnet, rfl⟩

lemma conformingReLUFunSubmodule_le_arrangementCPWLSubmodule {ι : Type*} {n : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) :
    conformingReLUFunSubmodule A ≤ arrangementCPWLSubmodule A := by
  rw [conformingReLUFunSubmodule_def, Submodule.span_le]
  rintro _ ⟨net, hnet, rfl⟩
  exact ReLUNetwork.eval_mem_arrangementCPWLSubmodule hnet 0

/-- The `ℝ`-submodule spanned by scalar functions representable by `A`-conforming `MaxoutNetwork`s.
-/
def conformingMaxoutFunSubmodule {ι : Type*} {n : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) : Submodule ℝ ((Fin n → ℝ) → ℝ) :=
  Submodule.span ℝ {f | ∃ net : MaxoutNetwork n 1,
    IsConformingMaxoutNetwork A net ∧ f = fun x ↦ net.eval x 0}

lemma conformingMaxoutFunSubmodule_def {ι : Type*} {n : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) :
    conformingMaxoutFunSubmodule A = Submodule.span ℝ {f | ∃ net : MaxoutNetwork n 1,
      IsConformingMaxoutNetwork A net ∧ f = fun x ↦ net.eval x 0} :=
  rfl

lemma mem_conformingMaxoutFunSubmodule_of_net {ι : Type*} {n : ℕ}
    {A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ} {net : MaxoutNetwork n 1}
    (hnet : IsConformingMaxoutNetwork A net) :
    (fun x ↦ net.eval x 0) ∈ conformingMaxoutFunSubmodule A :=
  Submodule.subset_span ⟨net, hnet, rfl⟩

lemma conformingMaxoutFunSubmodule_le_arrangementCPWLSubmodule {ι : Type*} {n : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) :
    conformingMaxoutFunSubmodule A ≤ arrangementCPWLSubmodule A := by
  rw [conformingMaxoutFunSubmodule_def, Submodule.span_le]
  rintro _ ⟨net, hnet, rfl⟩
  exact MaxoutNetwork.eval_mem_arrangementCPWLSubmodule hnet 0

/-- Dimension of the ambient space of real-valued set functions on `Fin n`:
`Module.finrank ℝ (Finset (Fin n) → ℝ) = 2 ^ n`. -/
theorem finrank_finset_fun_eq_two_pow (n : ℕ) :
    Module.finrank ℝ (Finset (Fin n) → ℝ) = 2 ^ n := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_finset, Fintype.card_fin]

private lemma relu_affine_mem_conforming {ι : Type*} {n : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) (g : (Fin n → ℝ) →ᴬ[ℝ] ℝ) :
    (fun x ↦ g x) ∈ conformingReLUFunSubmodule A := by
  let L : (Fin n → ℝ) →ᴬ[ℝ] (Fin 1 → ℝ) :=
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
      (fun _ : Fin 1 ↦ (1 : ℝ))).toContinuousAffineMap.comp g
  refine Submodule.subset_span ⟨.affine L, fun j ↦ ?_, by ext x; simp [L]⟩
  fin_cases j
  simpa [L] using IsArrangementCompatible.continuousAffineMap A g

private lemma maxout_affine_mem_conforming {ι : Type*} {n : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) (g : (Fin n → ℝ) →ᴬ[ℝ] ℝ) :
    (fun x ↦ g x) ∈ conformingMaxoutFunSubmodule A := by
  let L : (Fin n → ℝ) →ᴬ[ℝ] (Fin 1 → ℝ) :=
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
      (fun _ : Fin 1 ↦ (1 : ℝ))).toContinuousAffineMap.comp g
  refine Submodule.subset_span ⟨.affine L, fun j ↦ ?_, by ext x; simp [L]⟩
  fin_cases j
  simpa [L] using IsArrangementCompatible.continuousAffineMap A g

private lemma relu_posPart_braid_mem_conforming (i j : Fin 3)
    (hij : ∃ idx : Fin 3, ∀ x : Fin 3 → ℝ, (braidThreeArr idx).1 x = x i - x j) :
    (fun x : Fin 3 → ℝ ↦ max 0 (x i - x j)) ∈ conformingReLUFunSubmodule braidThreeArr := by
  obtain ⟨idx, hidx⟩ := hij
  let d : (Fin 3 → ℝ) →ᴬ[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).toContinuousAffineMap
  let L : (Fin 3 → ℝ) →ᴬ[ℝ] (Fin 1 → ℝ) :=
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
      (fun _ : Fin 1 ↦ (1 : ℝ))).toContinuousAffineMap.comp d
  let net : ReLUNetwork 3 1 :=
    .compReLU (.affine L) (ContinuousLinearMap.id ℝ (Fin 1 → ℝ)).toContinuousAffineMap
  have hconf : IsConformingReLUNetwork braidThreeArr net := by
    refine isConformingReLUNetwork_of_hidden (prev := .affine L)
      (fun m ↦ by
        fin_cases m
        have hcomp : (fun x : Fin 3 → ℝ ↦ L x 0) = d := funext fun x ↦ by simp [L]
        simpa [hcomp] using IsArrangementCompatible.continuousAffineMap braidThreeArr d)
      (fun m ↦ ?_) _
    fin_cases m
    simpa [L, d, hidx] using isArrangementCompatible_posPart_braidThreeArr idx
  exact Submodule.subset_span ⟨net, hconf, by ext x; simp [net, L, d]⟩

private lemma maxout_posPart_braid_mem_conforming (i j : Fin 3)
    (hij : ∃ idx : Fin 3, ∀ x : Fin 3 → ℝ, (braidThreeArr idx).1 x = x i - x j) :
    (fun x : Fin 3 → ℝ ↦ max 0 (x i - x j)) ∈ conformingMaxoutFunSubmodule braidThreeArr := by
  obtain ⟨idx, hidx⟩ := hij
  let d : (Fin 3 → ℝ) →ᴬ[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).toContinuousAffineMap
  let units : Fin 1 → Fin 2 → (Fin 3 → ℝ) →ᴬ[ℝ] ℝ := fun _ r ↦ if r = 0 then 0 else d
  let net : MaxoutNetwork 3 1 :=
    .compMaxout (.affine (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).toContinuousAffineMap) units
  have heval : (fun x : Fin 3 → ℝ ↦ net.eval x 0) = fun x ↦ max 0 (x i - x j) := by
    ext x
    change (Finset.univ : Finset (Fin 2)).sup' Finset.univ_nonempty (fun r ↦ units 0 r x) = _
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun r _ ↦ ?_) ?_
    · fin_cases r
      · simp [units]
      · simp [units, d]
    · exact max_le (by simp [units]) (by simp [units, d])
  have hconf : IsConformingMaxoutNetwork braidThreeArr net := by
    refine ⟨fun m ↦ IsArrangementCompatible.continuousAffineMap braidThreeArr
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) m).toContinuousAffineMap,
      fun m ↦ ?_⟩
    fin_cases m
    have hfun : (fun x ↦ net.eval x 0) = fun x ↦ max 0 ((braidThreeArr idx).1 x) := by
      ext x; rw [hidx x]; exact congrFun heval x
    have hmem := isArrangementCompatible_posPart_braidThreeArr idx
    simpa only [← hfun, net, MaxoutNetwork.eval_compMaxout] using hmem
  exact Submodule.subset_span ⟨net, hconf, heval.symm⟩

private lemma alphaOp_univ_finThree (G : Finset (Fin 3) → ℝ) :
    alphaOp (Finset.univ : Finset (Fin 3)) G =
      G {0, 1, 2} - G {0, 1} - G {0, 2} - G {1, 2} + G {0} + G {1} + G {2} - G ∅ := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  have hsingle : ∀ H : Finset (Fin 3) → ℝ, alphaOp {2} H = H {2} - H ∅ := fun H ↦ by
    rw [← Finset.insert_empty (a := (2 : Fin 3)), alphaOp_insert_notMem (Finset.notMem_empty 2)]
    simp only [alphaOp_apply, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty,
      tsub_zero, pow_zero, one_mul, Finset.insert_empty]
  rw [huniv, alphaOp_insert_notMem (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
    alphaOp_insert_notMem (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    alphaOp_insert_notMem (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    hsingle, hsingle, hsingle, hsingle]
  simp only [Finset.insert_empty]
  ring

private lemma linearIndependent_setFun_braidEight
    (b : Fin 8 → (Fin 3 → ℝ) → ℝ)
    (hb0 : b 0 = fun _ ↦ 1)
    (hb1 : b 1 = fun x ↦ x 0) (hb2 : b 2 = fun x ↦ x 1) (hb3 : b 3 = fun x ↦ x 2)
    (hb4 : b 4 = fun x ↦ max 0 (x 0 - x 1))
    (hb5 : b 5 = fun x ↦ max 0 (x 0 - x 2))
    (hb6 : b 6 = fun x ↦ max 0 (x 1 - x 2))
    (halpha : alphaOp (Finset.univ : Finset (Fin 3)) (setFunOf (b 7)) = 1) :
    LinearIndependent ℝ (fun i : Fin 8 ↦ setFunOf (b i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hca : alphaOp (Finset.univ : Finset (Fin 3))
      (∑ i : Fin 8, c i • setFunOf (b i)) = 0 := by rw [hc]; simp
  have hmap : alphaOp (Finset.univ : Finset (Fin 3)) (∑ i : Fin 8, c i • setFunOf (b i)) =
      ∑ i : Fin 8, c i * alphaOp (Finset.univ : Finset (Fin 3)) (setFunOf (b i)) := by
    change alphaOpLinearMap Finset.univ (∑ i : Fin 8, c i • setFunOf (b i)) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, alphaOpLinearMap_apply]
  have ha0 : alphaOp (Finset.univ : Finset (Fin 3)) (setFunOf (b 0)) = 0 := by
    rw [alphaOp_univ_finThree]; simp [hb0, setFunOf_apply]
  have ha1 : alphaOp (Finset.univ : Finset (Fin 3)) (setFunOf (b 1)) = 0 := by
    rw [alphaOp_univ_finThree]; simp [hb1, setFunOf_apply, indicatorVec_apply]
  have ha2 : alphaOp (Finset.univ : Finset (Fin 3)) (setFunOf (b 2)) = 0 := by
    rw [alphaOp_univ_finThree]; simp [hb2, setFunOf_apply, indicatorVec_apply]
  have ha3 : alphaOp (Finset.univ : Finset (Fin 3)) (setFunOf (b 3)) = 0 := by
    rw [alphaOp_univ_finThree]; simp [hb3, setFunOf_apply, indicatorVec_apply]
  have ha4 : alphaOp (Finset.univ : Finset (Fin 3)) (setFunOf (b 4)) = 0 := by
    rw [alphaOp_univ_finThree]; simp [hb4, setFunOf_apply, indicatorVec_apply]
  have ha5 : alphaOp (Finset.univ : Finset (Fin 3)) (setFunOf (b 5)) = 0 := by
    rw [alphaOp_univ_finThree]; simp [hb5, setFunOf_apply, indicatorVec_apply]
  have ha6 : alphaOp (Finset.univ : Finset (Fin 3)) (setFunOf (b 6)) = 0 := by
    rw [alphaOp_univ_finThree]; simp [hb6, setFunOf_apply, indicatorVec_apply]
  rw [hmap, Fin.sum_univ_eight, ha0, ha1, ha2, ha3, ha4, ha5, ha6, halpha] at hca
  have hc7 : c 7 = 0 := by linarith
  have hev (S : Finset (Fin 3)) : (∑ i : Fin 8, c i • setFunOf (b i)) S = 0 := by rw [hc]; rfl
  have h0 := hev ∅; have h2 := hev {2}; have h12 := hev {1, 2}; have h012 := hev {0, 1, 2}
  have h02 := hev {0, 2}; have h0v := hev {0}; have h1 := hev {1}
  simp only [Fin.sum_univ_eight, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hc7, zero_mul,
    add_zero, hb0, hb1, hb2, hb3, hb4, hb5, hb6, setFunOf_apply, indicatorVec_apply,
    Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at h0 h2 h12 h012 h02 h0v h1
  norm_num at h0 h2 h12 h012 h02 h0v h1
  have hc0 : c 0 = 0 := by linarith
  have hc3 : c 3 = 0 := by linarith
  have hc2 : c 2 = 0 := by linarith
  have hc1 : c 1 = 0 := by linarith
  have hc4 : c 4 = 0 := by linarith
  have hc5 : c 5 = 0 := by linarith
  have hc6 : c 6 = 0 := by linarith
  intro i; fin_cases i <;> assumption

private lemma eight_le_finrank_of_braidEight
    (W : Submodule ℝ ((Fin 3 → ℝ) → ℝ)) (hW : Module.Finite ℝ W)
    (b : Fin 8 → W)
    (hb0 : (b 0 : (Fin 3 → ℝ) → ℝ) = fun _ ↦ 1)
    (hb1 : (b 1 : (Fin 3 → ℝ) → ℝ) = fun x ↦ x 0)
    (hb2 : (b 2 : (Fin 3 → ℝ) → ℝ) = fun x ↦ x 1)
    (hb3 : (b 3 : (Fin 3 → ℝ) → ℝ) = fun x ↦ x 2)
    (hb4 : (b 4 : (Fin 3 → ℝ) → ℝ) = fun x ↦ max 0 (x 0 - x 1))
    (hb5 : (b 5 : (Fin 3 → ℝ) → ℝ) = fun x ↦ max 0 (x 0 - x 2))
    (hb6 : (b 6 : (Fin 3 → ℝ) → ℝ) = fun x ↦ max 0 (x 1 - x 2))
    (halpha : alphaOp (Finset.univ : Finset (Fin 3))
      (setFunOf (b 7 : (Fin 3 → ℝ) → ℝ)) = 1) :
    8 ≤ Module.finrank ℝ W := by
  let _ := hW
  let φ : W →ₗ[ℝ] (Finset (Fin 3) → ℝ) := (setFunOfLinearMap 3).comp W.subtype
  have hli := linearIndependent_setFun_braidEight (fun i ↦ (b i : (Fin 3 → ℝ) → ℝ))
    hb0 hb1 hb2 hb3 hb4 hb5 hb6 halpha
  have hliW : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    apply (Fintype.linearIndependent_iff.mp hli) c
    have h0 : φ (∑ i : Fin 8, c i • b i) = 0 := by rw [hc, map_zero]
    simpa [φ, map_sum, map_smul] using h0
  have hcard : Fintype.card (Fin 8) = 8 := Fintype.card_fin 8
  rw [← hcard, ← finrank_span_eq_card hliW]
  exact Submodule.finrank_le _

/-- `8 ≤ Module.finrank ℝ (conformingReLUFunSubmodule braidThreeArr)`, proved using `netBraidRelu`
and seven zero- and one-hidden-layer conforming ReLU networks. -/
theorem eight_le_finrank_conformingReLUFunSubmodule_braidThreeArr :
    8 ≤ Module.finrank ℝ (conformingReLUFunSubmodule braidThreeArr) := by
  have hfin_arr := finite_arrangementCPWLSubmodule braidThreeArr braidThreeArr_proper
  have hfin : Module.Finite ℝ (conformingReLUFunSubmodule braidThreeArr) :=
    Submodule.finiteDimensional_of_le
      (conformingReLUFunSubmodule_le_arrangementCPWLSubmodule braidThreeArr)
  let b : Fin 8 → conformingReLUFunSubmodule braidThreeArr :=
    ![ ⟨fun _ ↦ 1, relu_affine_mem_conforming braidThreeArr (ContinuousAffineMap.const ℝ _ 1)⟩,
       ⟨fun x ↦ x 0, relu_affine_mem_conforming braidThreeArr
         (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).toContinuousAffineMap⟩,
       ⟨fun x ↦ x 1, relu_affine_mem_conforming braidThreeArr
         (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).toContinuousAffineMap⟩,
       ⟨fun x ↦ x 2, relu_affine_mem_conforming braidThreeArr
         (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).toContinuousAffineMap⟩,
       ⟨fun x ↦ max 0 (x 0 - x 1), relu_posPart_braid_mem_conforming 0 1
         ⟨0, braidThreeArr_eval_zero_fst⟩⟩,
       ⟨fun x ↦ max 0 (x 0 - x 2), relu_posPart_braid_mem_conforming 0 2
         ⟨1, braidThreeArr_eval_one_fst⟩⟩,
       ⟨fun x ↦ max 0 (x 1 - x 2), relu_posPart_braid_mem_conforming 1 2
         ⟨2, braidThreeArr_eval_two_fst⟩⟩,
       ⟨fun x ↦ netBraidRelu.eval x 0,
         mem_conformingReLUFunSubmodule_of_net isConformingReLUNetwork_netBraidRelu⟩ ]
  refine eight_le_finrank_of_braidEight (conformingReLUFunSubmodule braidThreeArr) hfin b
    rfl rfl rfl rfl rfl rfl rfl ?_
  rw [alphaOp_univ_finThree]
  simp only [b, Matrix.cons_val, setFunOf_apply, netBraidRelu_eval, indicatorVec_apply,
    Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
  norm_num

/-- Counterexample refuting the verbatim Corollary (Dimensional collapse, `lines 823–827`) for
`braidThreeArr`-conforming ReLU networks: `7 < dim(conformingReLUFunSubmodule braidThreeArr)`. -/
theorem finrank_conformingReLUFunSubmodule_braidThreeArr_gt_bound :
    ∑ i ∈ Finset.range (2 + 1), Nat.choose 3 i <
      Module.finrank ℝ (conformingReLUFunSubmodule braidThreeArr) := by
  have hsum : ∑ i ∈ Finset.range (2 + 1), Nat.choose 3 i = 7 := by decide
  linarith [eight_le_finrank_conformingReLUFunSubmodule_braidThreeArr]

/-- `8 ≤ Module.finrank ℝ (conformingMaxoutFunSubmodule braidThreeArr)`, proved using
`netBraidMaxout` and seven zero- and one-hidden-layer conforming maxout networks. -/
theorem eight_le_finrank_conformingMaxoutFunSubmodule_braidThreeArr :
    8 ≤ Module.finrank ℝ (conformingMaxoutFunSubmodule braidThreeArr) := by
  have hfin_arr := finite_arrangementCPWLSubmodule braidThreeArr braidThreeArr_proper
  have hfin : Module.Finite ℝ (conformingMaxoutFunSubmodule braidThreeArr) :=
    Submodule.finiteDimensional_of_le
      (conformingMaxoutFunSubmodule_le_arrangementCPWLSubmodule braidThreeArr)
  let b : Fin 8 → conformingMaxoutFunSubmodule braidThreeArr :=
    ![ ⟨fun _ ↦ 1, maxout_affine_mem_conforming braidThreeArr (ContinuousAffineMap.const ℝ _ 1)⟩,
       ⟨fun x ↦ x 0, maxout_affine_mem_conforming braidThreeArr
         (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).toContinuousAffineMap⟩,
       ⟨fun x ↦ x 1, maxout_affine_mem_conforming braidThreeArr
         (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).toContinuousAffineMap⟩,
       ⟨fun x ↦ x 2, maxout_affine_mem_conforming braidThreeArr
         (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).toContinuousAffineMap⟩,
       ⟨fun x ↦ max 0 (x 0 - x 1), maxout_posPart_braid_mem_conforming 0 1
         ⟨0, braidThreeArr_eval_zero_fst⟩⟩,
       ⟨fun x ↦ max 0 (x 0 - x 2), maxout_posPart_braid_mem_conforming 0 2
         ⟨1, braidThreeArr_eval_one_fst⟩⟩,
       ⟨fun x ↦ max 0 (x 1 - x 2), maxout_posPart_braid_mem_conforming 1 2
         ⟨2, braidThreeArr_eval_two_fst⟩⟩,
       ⟨fun x ↦ netBraidMaxout.eval x 0,
         mem_conformingMaxoutFunSubmodule_of_net isConformingMaxoutNetwork_netBraidMaxout⟩ ]
  refine eight_le_finrank_of_braidEight (conformingMaxoutFunSubmodule braidThreeArr) hfin b
    rfl rfl rfl rfl rfl rfl rfl ?_
  rw [alphaOp_univ_finThree]
  simp only [b, Matrix.cons_val, setFunOf_apply, netBraidMaxout_eval, maxCoordThree_apply,
    indicatorVec_apply, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
  norm_num

/-- Counterexample refuting the verbatim Corollary (Dimensional collapse, `lines 823–827`) for
`braidThreeArr`-conforming maxout networks: `7 < dim(conformingMaxoutFunSubmodule braidThreeArr)`.
-/
theorem finrank_conformingMaxoutFunSubmodule_braidThreeArr_gt_bound :
    ∑ i ∈ Finset.range (2 + 1), Nat.choose 3 i <
      Module.finrank ℝ (conformingMaxoutFunSubmodule braidThreeArr) := by
  have hsum : ∑ i ∈ Finset.range (2 + 1), Nat.choose 3 i = 7 := by decide
  linarith [eight_le_finrank_conformingMaxoutFunSubmodule_braidThreeArr]

private lemma finrank_sub_arrangementCPWLSubmodule_le {ι : Type*} [Finite ι] {n k : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) (hproper : ∀ i, (A i).1 ≠ 0)
    (W : Submodule ℝ ((Fin n → ℝ) → ℝ)) (hW_arr : W ≤ arrangementCPWLSubmodule A)
    (hW_indep : W ≤ (indepSupportSpace (discriminantalMatroid n k)).comap (setFunOfLinearMap n))
    (hspan : ∀ K : HyperplaneArrangement.FaceOfDim A n,
      affineSpan ℝ (coneIndicatorSet (closure K.1.1)) = ⊤) :
    Module.finrank ℝ W ≤ ∑ i ∈ Finset.range (k + 1), Nat.choose n i := by
  let φ : W →ₗ[ℝ] indepSupportSpace (discriminantalMatroid n k) :=
    { toFun := fun f ↦ ⟨setFunOf f.1, hW_indep f.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hφ_inj : Function.Injective φ := by
    intro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ hfeq
    apply Subtype.ext
    ext x
    have hdiff : f₁ - f₂ ∈ arrangementCPWLSubmodule A :=
      hW_arr (W.sub_mem hf₁ hf₂)
    have hF0 : setFunOf (f₁ - f₂) = 0 := by
      ext T
      have hT : setFunOf f₁ T = setFunOf f₂ T := congr_fun (congrArg Subtype.val hfeq) T
      rw [setFunOf_apply, Pi.sub_apply, ← setFunOf_apply f₁, ← setFunOf_apply f₂, hT, sub_self,
        Pi.zero_apply]
    have hcov : x ∈ ⋃ K : HyperplaneArrangement.FaceOfDim A n, closure K.1.1 := by
      rw [iUnion_closure_faceOfDim_eq_univ A hproper]
      exact Set.mem_univ x
    obtain ⟨K, hKx⟩ := Set.mem_iUnion.mp hcov
    obtain ⟨g, hg⟩ := ((mem_arrangementCPWLSubmodule_iff A _).mp hdiff).eqOn_closure K
    have hg0 : g = 0 := by
      refine eq_of_affine_eqOn_affineSpan_eq_top (hspan K) ?_
      rintro _ ⟨hmem, T, rfl⟩
      calc
        g (indicatorVec T) = (f₁ - f₂) (indicatorVec T) := (hg hmem).symm
        _ = setFunOf (f₁ - f₂) T := rfl
        _ = 0 := congr_fun hF0 T
    have hsub0 : (f₁ - f₂) x = 0 := by
      calc
        (f₁ - f₂) x = g x := hg hKx
        _ = 0 := by rw [hg0]; rfl
    exact sub_eq_zero.mp hsub0
  have hle := LinearMap.finrank_le_finrank_of_injective hφ_inj
  rwa [finrank_indepSupportSpace_unif] at hle

/-- Repaired Corollary (Dimensional collapse, `lines 823–831`, ReLU networks): if `A` is finite and
proper, every full-dimensional chamber closure has `coneIndicatorSet (closure K.1.1)` affinely
spanning `ℝ^n`, and every `A`-conforming ReLU network induces a set function in
`indepSupportSpace (discriminantalMatroid n k)`, then
`dim(conformingReLUFunSubmodule A) ≤ ∑ i ∈ Finset.range (k + 1), Nat.choose n i`. -/
theorem finrank_conformingReLUFunSubmodule_le {ι : Type*} [Finite ι] {n k : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) (hproper : ∀ i, (A i).1 ≠ 0)
    (hmaps : ∀ net : ReLUNetwork n 1, IsConformingReLUNetwork A net →
      setFunOf (fun x ↦ net.eval x 0) ∈ indepSupportSpace (discriminantalMatroid n k))
    (hspan : ∀ K : HyperplaneArrangement.FaceOfDim A n,
      affineSpan ℝ (coneIndicatorSet (closure K.1.1)) = ⊤) :
    Module.finrank ℝ (conformingReLUFunSubmodule A) ≤
      ∑ i ∈ Finset.range (k + 1), Nat.choose n i := by
  refine finrank_sub_arrangementCPWLSubmodule_le A hproper (conformingReLUFunSubmodule A)
    (conformingReLUFunSubmodule_le_arrangementCPWLSubmodule A) ?_ hspan
  rw [conformingReLUFunSubmodule_def, Submodule.span_le]
  rintro _ ⟨net, hnet, rfl⟩
  exact hmaps net hnet

/-- Repaired Corollary (Dimensional collapse, `lines 823–831`, maxout networks): under the same
hypotheses for `A`-conforming maxout networks,
`dim(conformingMaxoutFunSubmodule A) ≤ ∑ i ∈ Finset.range (k + 1), Nat.choose n i`. -/
theorem finrank_conformingMaxoutFunSubmodule_le {ι : Type*} [Finite ι] {n k : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) (hproper : ∀ i, (A i).1 ≠ 0)
    (hmaps : ∀ net : MaxoutNetwork n 1, IsConformingMaxoutNetwork A net →
      setFunOf (fun x ↦ net.eval x 0) ∈ indepSupportSpace (discriminantalMatroid n k))
    (hspan : ∀ K : HyperplaneArrangement.FaceOfDim A n,
      affineSpan ℝ (coneIndicatorSet (closure K.1.1)) = ⊤) :
    Module.finrank ℝ (conformingMaxoutFunSubmodule A) ≤
      ∑ i ∈ Finset.range (k + 1), Nat.choose n i := by
  refine finrank_sub_arrangementCPWLSubmodule_le A hproper (conformingMaxoutFunSubmodule A)
    (conformingMaxoutFunSubmodule_le_arrangementCPWLSubmodule A) ?_ hspan
  rw [conformingMaxoutFunSubmodule_def, Submodule.span_le]
  rintro _ ⟨net, hnet, rfl⟩
  exact hmaps net hnet

end DimensionalCollapse

end Papers.arxiv_2604_02480

end
