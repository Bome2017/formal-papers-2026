module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pragnya Das, "Piecewise Linear Functions and
   Neural Network Expressivity via Discriminantal Arrangements", arXiv:2604.02480,
   https://arxiv.org/abs/2604.02480. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2604_02480.ArrangementRealization
public import Papers.arxiv_2604_02480.K2Structure

import PaperLib.Topology.PL.Lattice

/-!
# Arrangement-Conforming Neural Network Architectures and Closure

Formalization of Sections 6.1 and 6.2 (`lines 691–700`, `760–784`) of Pragnya Das, *Piecewise
Linear Functions and Neural Network Expressivity via Discriminantal Arrangements*
(`arXiv:2604.02480`), defining feedforward ReLU and maxout neural networks and their
$\mathcal{A}$-conformance predicates, establishing affine closure, half-space ReLU compatibility,
and chamber-comparable pointwise maximum and minimum closure, providing an explicit
pointwise-maximum counterexample on `braidThreeArr`, and deducing that every output neuron of an
$\mathcal{A}$-conforming network lies in `arrangementCPWLSubmodule A`.

## Main declarations

- **Feedforward ReLU and maxout architectures (`lines 691–700`)**:
  - `Papers.arxiv_2604_02480.ReLUNetwork`,
    `Papers.arxiv_2604_02480.ReLUNetwork.eval`,
    `Papers.arxiv_2604_02480.ReLUNetwork.eval_affine`,
    `Papers.arxiv_2604_02480.ReLUNetwork.eval_compReLU`,
    `Papers.arxiv_2604_02480.ReLUNetwork.isPiecewiseAffineOn_eval`,
    `Papers.arxiv_2604_02480.IsConformingReLUNetwork`,
    `Papers.arxiv_2604_02480.isConformingReLUNetwork_affine_iff`,
    `Papers.arxiv_2604_02480.isConformingReLUNetwork_compReLU_iff`.
  - `Papers.arxiv_2604_02480.MaxoutNetwork`,
    `Papers.arxiv_2604_02480.MaxoutNetwork.eval`,
    `Papers.arxiv_2604_02480.MaxoutNetwork.eval_affine`,
    `Papers.arxiv_2604_02480.MaxoutNetwork.eval_compMaxout`,
    `Papers.arxiv_2604_02480.MaxoutNetwork.isPiecewiseAffineOn_eval`,
    `Papers.arxiv_2604_02480.IsConformingMaxoutNetwork`,
    `Papers.arxiv_2604_02480.isConformingMaxoutNetwork_affine_iff`,
    `Papers.arxiv_2604_02480.isConformingMaxoutNetwork_compMaxout_iff`.
- **Closure operations and network compatibility (`lines 763–780`)**:
  - `Papers.arxiv_2604_02480.isArrangementCompatible_affine_comp`,
    `Papers.arxiv_2604_02480.isArrangementCompatible_comp_affine_scalar`,
    `Papers.arxiv_2604_02480.isArrangementCompatible_posPart_hyperplane`,
    `Papers.arxiv_2604_02480.not_closed_sup_arrangementCPWLSubmodule_braidThreeArr`,
    `Papers.arxiv_2604_02480.isArrangementCompatible_sup_of_comparable`,
    `Papers.arxiv_2604_02480.isArrangementCompatible_inf_of_comparable`,
    `Papers.arxiv_2604_02480.isConformingReLUNetwork_of_hidden`,
    `Papers.arxiv_2604_02480.ReLUNetwork.eval_mem_arrangementCPWLSubmodule`,
    `Papers.arxiv_2604_02480.ReLUNetwork.compReLU_eval_mem_arrangementCPWLSubmodule`,
    `Papers.arxiv_2604_02480.MaxoutNetwork.eval_mem_arrangementCPWLSubmodule`.

## Source correspondence

In `main.tex`:

- Section 6.1 (`lines 691–700`): `ReLUNetwork`, `MaxoutNetwork`, `IsConformingReLUNetwork`,
  `IsConformingMaxoutNetwork`.
- Section 6.2 (`lines 763–780`): `isArrangementCompatible_affine_comp`,
  `isArrangementCompatible_comp_affine_scalar`, `isArrangementCompatible_posPart_hyperplane`,
  `not_closed_sup_arrangementCPWLSubmodule_braidThreeArr`,
  `isArrangementCompatible_sup_of_comparable`, `isArrangementCompatible_inf_of_comparable`,
  `isConformingReLUNetwork_of_hidden`, `ReLUNetwork.eval_mem_arrangementCPWLSubmodule`,
  `ReLUNetwork.compReLU_eval_mem_arrangementCPWLSubmodule`,
  `MaxoutNetwork.eval_mem_arrangementCPWLSubmodule`.

## Formalization Notes

- **Pointwise maximum closure (`lines 763–771`)**: On `braidThreeArr`
  (`IsDiscriminantalArrangement 3 2 braidThreeArr`), `0` and `x ↦ x 0` belong to
  `arrangementCPWLSubmodule braidThreeArr`, whereas `x ↦ max 0 (x 0)` breaks along `x 0 = 0` inside
  the open chamber `{x₀ > x₁ > x₂}` (`not_closed_sup_arrangementCPWLSubmodule_braidThreeArr`).
  Closure holds under chamber-wise comparability (`isArrangementCompatible_sup_of_comparable`,
  `isArrangementCompatible_inf_of_comparable`).
-/

@[expose] public section

namespace Papers.arxiv_2604_02480

/-! ### 1. Feedforward ReLU and Maxout Neural Networks -/

section Architectures

/-- Layered feedforward neural network with ReLU activations mapping `ℝ^{dIn}` to `ℝ^{dOut}`. -/
inductive ReLUNetwork (dIn : ℕ) : ℕ → Type
  | affine {dOut : ℕ} (L : (Fin dIn → ℝ) →ᴬ[ℝ] (Fin dOut → ℝ)) : ReLUNetwork dIn dOut
  | compReLU {dMid dOut : ℕ} (prev : ReLUNetwork dIn dMid)
      (L : (Fin dMid → ℝ) →ᴬ[ℝ] (Fin dOut → ℝ)) : ReLUNetwork dIn dOut

/-- Function `(Fin dIn → ℝ) → (Fin dOut → ℝ)` computed by a `ReLUNetwork`. -/
def ReLUNetwork.eval {dIn : ℕ} :
    ∀ {dOut : ℕ}, ReLUNetwork dIn dOut → (Fin dIn → ℝ) → (Fin dOut → ℝ)
  | _, .affine L, x => L x
  | _, .compReLU prev L, x => L fun i ↦ max 0 (prev.eval x i)

@[simp]
lemma ReLUNetwork.eval_affine {dIn dOut : ℕ}
    (L : (Fin dIn → ℝ) →ᴬ[ℝ] (Fin dOut → ℝ)) (x : Fin dIn → ℝ) :
    (ReLUNetwork.affine L).eval x = L x :=
  rfl

@[simp]
lemma ReLUNetwork.eval_compReLU {dIn dMid dOut : ℕ} (prev : ReLUNetwork dIn dMid)
    (L : (Fin dMid → ℝ) →ᴬ[ℝ] (Fin dOut → ℝ)) (x : Fin dIn → ℝ) :
    (ReLUNetwork.compReLU prev L).eval x = L fun i ↦ max 0 (prev.eval x i) :=
  rfl

/-- Every `ReLUNetwork` computes a globally piecewise-affine (hence CPWL) map on `Fin dIn → ℝ`. -/
theorem ReLUNetwork.isPiecewiseAffineOn_eval {dIn : ℕ} :
    ∀ {dOut : ℕ} (net : ReLUNetwork dIn dOut),
      TauCeti.IsPiecewiseAffineOn net.eval Set.univ
  | _, .affine L => TauCeti.isPiecewiseAffineOn_continuousAffineMap L Set.univ
  | _, .compReLU prev L => by
      have hprev := ReLUNetwork.isPiecewiseAffineOn_eval prev
      have hact : TauCeti.IsPiecewiseAffineOn (fun x i ↦ max 0 (prev.eval x i)) Set.univ := by
        rw [TauCeti.isPiecewiseAffineOn_pi_iff]
        intro i
        exact ((hprev.eval i).posPart).congr fun x _ ↦ max_comm 0 (prev.eval x i)
      exact (TauCeti.isPiecewiseAffineOn_continuousAffineMap L Set.univ).comp hact
        (Set.mapsTo_univ _ _)

/-- Predicate asserting that every neuron function of a `ReLUNetwork` (pre-activations, ReLU
activations, and output neurons) is compatible with the arrangement `A`. -/
def IsConformingReLUNetwork {ι : Type*} {n : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) :
    ∀ {dOut : ℕ}, ReLUNetwork n dOut → Prop
  | _, .affine L => ∀ j, IsArrangementCompatible A (fun x ↦ L x j)
  | _, .compReLU prev L =>
      IsConformingReLUNetwork A prev ∧
        (∀ i, IsArrangementCompatible A (fun x ↦ max 0 (prev.eval x i))) ∧
        (∀ j, IsArrangementCompatible A (fun x ↦ L (fun i ↦ max 0 (prev.eval x i)) j))

@[simp]
lemma isConformingReLUNetwork_affine_iff {ι : Type*} {n dOut : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) (L : (Fin n → ℝ) →ᴬ[ℝ] (Fin dOut → ℝ)) :
    IsConformingReLUNetwork A (.affine L) ↔ ∀ j, IsArrangementCompatible A (fun x ↦ L x j) :=
  Iff.rfl

@[simp]
lemma isConformingReLUNetwork_compReLU_iff {ι : Type*} {n dMid dOut : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) (prev : ReLUNetwork n dMid)
    (L : (Fin dMid → ℝ) →ᴬ[ℝ] (Fin dOut → ℝ)) :
    IsConformingReLUNetwork A (.compReLU prev L) ↔
      IsConformingReLUNetwork A prev ∧
        (∀ i, IsArrangementCompatible A (fun x ↦ max 0 (prev.eval x i))) ∧
        (∀ j, IsArrangementCompatible A (fun x ↦ L (fun i ↦ max 0 (prev.eval x i)) j)) :=
  Iff.rfl

/-- Layered feedforward neural network with maxout units mapping `ℝ^{dIn}` to `ℝ^{dOut}`. -/
inductive MaxoutNetwork (dIn : ℕ) : ℕ → Type
  | affine {dOut : ℕ} (L : (Fin dIn → ℝ) →ᴬ[ℝ] (Fin dOut → ℝ)) : MaxoutNetwork dIn dOut
  | compMaxout {dMid dOut k : ℕ} (prev : MaxoutNetwork dIn dMid)
      (units : Fin dOut → Fin (k + 1) → (Fin dMid → ℝ) →ᴬ[ℝ] ℝ) : MaxoutNetwork dIn dOut

/-- Function `(Fin dIn → ℝ) → (Fin dOut → ℝ)` computed by a `MaxoutNetwork`. -/
def MaxoutNetwork.eval {dIn : ℕ} :
    ∀ {dOut : ℕ}, MaxoutNetwork dIn dOut → (Fin dIn → ℝ) → (Fin dOut → ℝ)
  | _, .affine L, x => L x
  | _, .compMaxout prev units, x => fun j ↦
      Finset.univ.sup' Finset.univ_nonempty fun r ↦ units j r (prev.eval x)

@[simp]
lemma MaxoutNetwork.eval_affine {dIn dOut : ℕ}
    (L : (Fin dIn → ℝ) →ᴬ[ℝ] (Fin dOut → ℝ)) (x : Fin dIn → ℝ) :
    (MaxoutNetwork.affine L).eval x = L x :=
  rfl

@[simp]
lemma MaxoutNetwork.eval_compMaxout {dIn dMid dOut k : ℕ} (prev : MaxoutNetwork dIn dMid)
    (units : Fin dOut → Fin (k + 1) → (Fin dMid → ℝ) →ᴬ[ℝ] ℝ) (x : Fin dIn → ℝ) :
    (MaxoutNetwork.compMaxout prev units).eval x =
      fun j ↦ Finset.univ.sup' Finset.univ_nonempty fun r ↦ units j r (prev.eval x) :=
  rfl

/-- Every `MaxoutNetwork` computes a globally piecewise-affine (hence CPWL) map on `Fin dIn → ℝ`.
-/
theorem MaxoutNetwork.isPiecewiseAffineOn_eval {dIn : ℕ} :
    ∀ {dOut : ℕ} (net : MaxoutNetwork dIn dOut),
      TauCeti.IsPiecewiseAffineOn net.eval Set.univ
  | _, .affine L => TauCeti.isPiecewiseAffineOn_continuousAffineMap L Set.univ
  | _, .compMaxout prev units => by
      have hprev := MaxoutNetwork.isPiecewiseAffineOn_eval prev
      rw [TauCeti.isPiecewiseAffineOn_pi_iff]
      intro j
      refine TauCeti.IsPiecewiseAffineOn.finsetSup' Finset.univ_nonempty fun r _ ↦ ?_
      exact (TauCeti.isPiecewiseAffineOn_continuousAffineMap (units j r) Set.univ).comp hprev
        (Set.mapsTo_univ _ _)

/-- Predicate asserting that every unit of a `MaxoutNetwork` computes a function compatible with the
hyperplane arrangement `A`. -/
def IsConformingMaxoutNetwork {ι : Type*} {n : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) :
    ∀ {dOut : ℕ}, MaxoutNetwork n dOut → Prop
  | _, .affine L => ∀ j, IsArrangementCompatible A (fun x ↦ L x j)
  | _, .compMaxout prev units =>
      IsConformingMaxoutNetwork A prev ∧
        ∀ j, IsArrangementCompatible A
          (fun x ↦ Finset.univ.sup' Finset.univ_nonempty fun r ↦ units j r (prev.eval x))

@[simp]
lemma isConformingMaxoutNetwork_affine_iff {ι : Type*} {n dOut : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) (L : (Fin n → ℝ) →ᴬ[ℝ] (Fin dOut → ℝ)) :
    IsConformingMaxoutNetwork A (.affine L) ↔ ∀ j, IsArrangementCompatible A (fun x ↦ L x j) :=
  Iff.rfl

@[simp]
lemma isConformingMaxoutNetwork_compMaxout_iff {ι : Type*} {n dMid dOut k : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) (prev : MaxoutNetwork n dMid)
    (units : Fin dOut → Fin (k + 1) → (Fin dMid → ℝ) →ᴬ[ℝ] ℝ) :
    IsConformingMaxoutNetwork A (.compMaxout prev units) ↔
      IsConformingMaxoutNetwork A prev ∧
        ∀ j, IsArrangementCompatible A
          (fun x ↦ Finset.univ.sup' Finset.univ_nonempty fun r ↦ units j r (prev.eval x)) :=
  Iff.rfl

end Architectures

/-! ### 2. Closure Under Network Operations (`lines 763–780`) -/

section ClosureOperations

private lemma eval_nonneg_of_mem_face {ι : Type*} {n : ℕ}
    {A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ} {F : HyperplaneArrangement.FaceOfDim A n}
    {x₀ x : Fin n → ℝ} (hx₀ : x₀ ∈ F.1.1) (hx : x ∈ F.1.1) (i : ι)
    (h0 : 0 ≤ HyperplaneArrangement.eval (A i) x₀) :
    0 ≤ HyperplaneArrangement.eval (A i) x := by
  have hs : SignType.sign (HyperplaneArrangement.eval (A i) x) =
      SignType.sign (HyperplaneArrangement.eval (A i) x₀) := by
    have hE := (HyperplaneArrangement.signOfFace_eq_signVector hx).symm.trans
      (HyperplaneArrangement.signOfFace_eq_signVector hx₀)
    simpa [HyperplaneArrangement.signVector_apply] using congrFun hE i
  rcases lt_or_eq_of_le h0 with hpos | heq
  · rw [sign_eq_one_iff.mpr hpos, sign_eq_one_iff] at hs
    exact hs.le
  · rw [sign_eq_zero_iff.mpr heq.symm, sign_eq_zero_iff] at hs
    exact hs.symm.le

private lemma eval_nonpos_of_mem_face {ι : Type*} {n : ℕ}
    {A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ} {F : HyperplaneArrangement.FaceOfDim A n}
    {x₀ x : Fin n → ℝ} (hx₀ : x₀ ∈ F.1.1) (hx : x ∈ F.1.1) (i : ι)
    (h0 : HyperplaneArrangement.eval (A i) x₀ ≤ 0) :
    HyperplaneArrangement.eval (A i) x ≤ 0 := by
  have hs : SignType.sign (HyperplaneArrangement.eval (A i) x) =
      SignType.sign (HyperplaneArrangement.eval (A i) x₀) := by
    have hE := (HyperplaneArrangement.signOfFace_eq_signVector hx).symm.trans
      (HyperplaneArrangement.signOfFace_eq_signVector hx₀)
    simpa [HyperplaneArrangement.signVector_apply] using congrFun hE i
  rcases lt_or_eq_of_le h0 with hneg | heq
  · rw [sign_eq_neg_one_iff.mpr hneg, sign_eq_neg_one_iff] at hs
    exact hs.le
  · rw [sign_eq_zero_iff.mpr heq, sign_eq_zero_iff] at hs
    exact hs.le

/-- For any central hyperplane arrangement `A` and sign `s ∈ {1, -1}`, the half-space ReLU neuron
`x ↦ max 0 (s * (A i).1 x)` is `A`-compatible. -/
theorem isArrangementCompatible_posPart_hyperplane {ι : Type*} {n : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) (hcentral : IsCentralArrangement A)
    (i : ι) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    IsArrangementCompatible A (fun x ↦ max 0 (s * (A i).1 x)) := by
  let g : (Fin n → ℝ) →ᴬ[ℝ] ℝ := (s • (A i).1).toContinuousLinearMap.toContinuousAffineMap
  have hg_apply (x : Fin n → ℝ) : g x = s * (A i).1 x := rfl
  have hpa : TauCeti.IsPiecewiseAffineOn (fun x ↦ max 0 (s * (A i).1 x)) Set.univ :=
    (TauCeti.isPiecewiseAffineOn_const (c := (0 : ℝ))).sup
      ((TauCeti.isPiecewiseAffineOn_continuousAffineMap g Set.univ).congr fun x _ ↦
        (hg_apply x).symm)
  rw [isArrangementCompatible_iff A _]
  refine ⟨hpa, fun F ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := F.1.2.1
  have hAi : HyperplaneArrangement.eval (A i) = (A i).1 := by
    ext y
    rw [HyperplaneArrangement.eval_def, (isCentralArrangement_iff A).mp hcentral i, sub_zero]
  rcases hs with rfl | rfl
  · by_cases h0 : 0 ≤ (A i).1 x₀
    · refine ⟨g, fun x hx ↦ ?_⟩
      have hge := eval_nonneg_of_mem_face hx₀ hx i (by simpa [hAi] using h0)
      rw [hAi] at hge
      dsimp only; rw [hg_apply, one_mul, max_eq_right hge]
    · refine ⟨0, fun x hx ↦ ?_⟩
      have hle := eval_nonpos_of_mem_face hx₀ hx i (by simpa [hAi] using (lt_of_not_ge h0).le)
      rw [hAi] at hle
      dsimp only; rw [ContinuousAffineMap.zero_apply, one_mul, max_eq_left hle]
  · by_cases h0 : (A i).1 x₀ ≤ 0
    · refine ⟨g, fun x hx ↦ ?_⟩
      have hle := eval_nonpos_of_mem_face hx₀ hx i (by simpa [hAi] using h0)
      rw [hAi] at hle
      dsimp only; rw [hg_apply, max_eq_right (by linarith)]
    · refine ⟨0, fun x hx ↦ ?_⟩
      have hge := eval_nonneg_of_mem_face hx₀ hx i (by simpa [hAi] using (lt_of_not_ge h0).le)
      rw [hAi] at hge
      dsimp only; rw [ContinuousAffineMap.zero_apply, max_eq_left (by linarith)]

/-- Affine closure (Proposition 6.4): composing a finite family of `A`-compatible CPWL functions
with any continuous affine map `L : (Fin d → ℝ) →ᴬ[ℝ] ℝ` yields an `A`-compatible CPWL function.
-/
theorem isArrangementCompatible_affine_comp {ι : Type*} {n d : ℕ}
    {A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ} {f : (Fin n → ℝ) → Fin d → ℝ}
    (hf : ∀ i, (fun x ↦ f x i) ∈ arrangementCPWLSubmodule A) (L : (Fin d → ℝ) →ᴬ[ℝ] ℝ) :
    (fun x ↦ L (f x)) ∈ arrangementCPWLSubmodule A := by
  have hdecomp : (fun x ↦ L (f x)) =
      (fun _ ↦ L 0) + ∑ i : Fin d, (L.contLinear (Pi.single i 1)) • (fun x ↦ f x i) := by
    ext x
    have hy : f x = ∑ i : Fin d, f x i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hl : L (f x) = L.contLinear (f x) + L 0 := by
      simpa [vadd_eq_add] using L.map_vadd 0 (f x)
    rw [hl, hy, map_sum, add_comm]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_smul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hdecomp]
  refine (arrangementCPWLSubmodule A).add_mem ?_ ?_
  · exact (mem_arrangementCPWLSubmodule_iff A _).mpr (IsArrangementCompatible.const A (L 0))
  · exact Submodule.sum_mem (arrangementCPWLSubmodule A) fun i _ ↦
      (arrangementCPWLSubmodule A).smul_mem _ (hf i)

/-- Scalar affine transformations `x ↦ c * f x + d` preserve arrangement compatibility. -/
theorem isArrangementCompatible_comp_affine_scalar {ι : Type*} {n : ℕ}
    {A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ} {f : (Fin n → ℝ) → ℝ}
    (hf : f ∈ arrangementCPWLSubmodule A) (c d : ℝ) :
    (fun x ↦ c * f x + d) ∈ arrangementCPWLSubmodule A :=
  (arrangementCPWLSubmodule A).add_mem ((arrangementCPWLSubmodule A).smul_mem c hf)
    ((mem_arrangementCPWLSubmodule_iff A _).mpr (IsArrangementCompatible.const A d))

/-- Counterexample refuting verbatim pointwise-`max` closure (`lines 763–771`): on
`braidThreeArr`, `0` and `x ↦ x 0` lie in `arrangementCPWLSubmodule braidThreeArr`, yet
`x ↦ max 0 (x 0)` breaks on `{x 0 = 0}` inside the open chamber `{x₀ > x₁ > x₂}`. -/
theorem not_closed_sup_arrangementCPWLSubmodule_braidThreeArr :
    ∃ f₁ f₂ : (Fin 3 → ℝ) → ℝ,
      f₁ ∈ arrangementCPWLSubmodule braidThreeArr ∧
      f₂ ∈ arrangementCPWLSubmodule braidThreeArr ∧
      (fun x ↦ max (f₁ x) (f₂ x)) ∉ arrangementCPWLSubmodule braidThreeArr := by
  refine ⟨fun _ ↦ 0, fun x ↦ x 0, (arrangementCPWLSubmodule braidThreeArr).zero_mem, ?_, ?_⟩
  · exact (mem_arrangementCPWLSubmodule_iff braidThreeArr _).mpr
      (IsArrangementCompatible.continuousAffineMap braidThreeArr
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).toContinuousAffineMap)
  · intro hmem
    let p₀ : Fin 3 → ℝ := ![-1, -2, -3]
    let pₘ : Fin 3 → ℝ := ![0, -1, -2]
    let p₁ : Fin 3 → ℝ := ![1, 0, -1]
    let F₀ : HyperplaneArrangement.FaceOfDim braidThreeArr 3 :=
      ⟨HyperplaneArrangement.faceAt braidThreeArr p₁, by
        refine le_antisymm ?_ ?_
        · simpa [Module.finrank_fin_fun] using
            HyperplaneArrangement.faceDim_le_finrank
              (HyperplaneArrangement.faceAt braidThreeArr p₁).1
        · refine HyperplaneArrangement.le_faceDim_of_openBox (k := 3) (L := LinearMap.id)
            (fun _ _ h ↦ h) (a := ![0.9, -0.1, -1.1]) (b := ![1.1, 0.1, -0.9])
            (fun i ↦ by fin_cases i <;> norm_num) ?_
          rintro _ ⟨w, hw, rfl⟩
          rw [HyperplaneArrangement.coe_faceAt, HyperplaneArrangement.mem_faceOfPoint_iff,
            signVector_braidThreeArr_eq_iff]
          have h0 := hw 0 (Set.mem_univ 0)
          have h1 := hw 1 (Set.mem_univ 1)
          have h2 := hw 2 (Set.mem_univ 2)
          norm_num at h0 h1 h2
          intro i j
          fin_cases i <;> fin_cases j <;> dsimp [p₁]
          · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
          · exact iff_of_false (by linarith) (by norm_num)
          · exact iff_of_false (by linarith) (by norm_num)
          · exact iff_of_true (by linarith) (by norm_num)
          · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
          · exact iff_of_false (by linarith) (by norm_num)
          · exact iff_of_true (by linarith) (by norm_num)
          · exact iff_of_true (by linarith) (by norm_num)
          · exact iff_of_false (lt_irrefl _) (lt_irrefl _)⟩
    have hp₀ : p₀ ∈ F₀.1.1 := by
      rw [HyperplaneArrangement.coe_faceAt, HyperplaneArrangement.mem_faceOfPoint_iff,
        signVector_braidThreeArr_eq_iff]
      intro i j; fin_cases i <;> fin_cases j <;> norm_num [p₀, p₁]
    have hpₘ : pₘ ∈ F₀.1.1 := by
      rw [HyperplaneArrangement.coe_faceAt, HyperplaneArrangement.mem_faceOfPoint_iff,
        signVector_braidThreeArr_eq_iff]
      intro i j; fin_cases i <;> fin_cases j <;> norm_num [pₘ, p₁]
    have hp₁ : p₁ ∈ F₀.1.1 := HyperplaneArrangement.self_mem_faceOfPoint braidThreeArr p₁
    obtain ⟨g, hg⟩ := ((isArrangementCompatible_iff braidThreeArr _).mp
      ((mem_arrangementCPWLSubmodule_iff braidThreeArr _).mp hmem)).2 F₀
    have hg0 : g p₀ = 0 := by simpa [p₀] using (hg hp₀).symm
    have hgm : g pₘ = 0 := by simpa [pₘ] using (hg hpₘ).symm
    have hg1 : g p₁ = 1 := by simpa [p₁] using (hg hp₁).symm
    have hstep1 : p₀ + ![1, 1, 1] = pₘ := by ext i; fin_cases i <;> norm_num [p₀, pₘ]
    have hstep2 : pₘ + ![1, 1, 1] = p₁ := by ext i; fin_cases i <;> norm_num [pₘ, p₁]
    have hv1 := g.map_vadd p₀ (![1, 1, 1] : Fin 3 → ℝ)
    have hv2 := g.map_vadd pₘ (![1, 1, 1] : Fin 3 → ℝ)
    simp only [vadd_eq_add] at hv1 hv2
    rw [add_comm (![1, 1, 1] : Fin 3 → ℝ) p₀, hstep1] at hv1
    rw [add_comm (![1, 1, 1] : Fin 3 → ℝ) pₘ, hstep2] at hv2
    linarith [hg0, hgm, hg1, hv1, hv2]

/-- Repaired Proposition 6.4 (pointwise maximum): `arrangementCPWLSubmodule A` is closed under
pointwise `max` whenever `f₁` and `f₂` are comparable on each full-dimensional face of `A`. -/
theorem isArrangementCompatible_sup_of_comparable {ι : Type*} {n : ℕ}
    {A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ} {f₁ f₂ : (Fin n → ℝ) → ℝ}
    (hf₁ : f₁ ∈ arrangementCPWLSubmodule A) (hf₂ : f₂ ∈ arrangementCPWLSubmodule A)
    (hcomp : ∀ F : HyperplaneArrangement.FaceOfDim A n,
      (∀ x ∈ F.1.1, f₁ x ≤ f₂ x) ∨ (∀ x ∈ F.1.1, f₂ x ≤ f₁ x)) :
    (fun x ↦ max (f₁ x) (f₂ x)) ∈ arrangementCPWLSubmodule A := by
  rw [mem_arrangementCPWLSubmodule_iff, isArrangementCompatible_iff] at hf₁ hf₂ ⊢
  refine ⟨hf₁.1.sup hf₂.1, fun F ↦ ?_⟩
  rcases hcomp F with h12 | h21
  · obtain ⟨g₂, hg₂⟩ := hf₂.2 F
    exact ⟨g₂, fun x hx ↦ (max_eq_right (h12 x hx)).trans (hg₂ hx)⟩
  · obtain ⟨g₁, hg₁⟩ := hf₁.2 F
    exact ⟨g₁, fun x hx ↦ (max_eq_left (h21 x hx)).trans (hg₁ hx)⟩

/-- Repaired Proposition 6.4 (pointwise minimum): `arrangementCPWLSubmodule A` is closed under
pointwise `min` whenever `f₁` and `f₂` are comparable on each full-dimensional face of `A`. -/
theorem isArrangementCompatible_inf_of_comparable {ι : Type*} {n : ℕ}
    {A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ} {f₁ f₂ : (Fin n → ℝ) → ℝ}
    (hf₁ : f₁ ∈ arrangementCPWLSubmodule A) (hf₂ : f₂ ∈ arrangementCPWLSubmodule A)
    (hcomp : ∀ F : HyperplaneArrangement.FaceOfDim A n,
      (∀ x ∈ F.1.1, f₁ x ≤ f₂ x) ∨ (∀ x ∈ F.1.1, f₂ x ≤ f₁ x)) :
    (fun x ↦ min (f₁ x) (f₂ x)) ∈ arrangementCPWLSubmodule A := by
  rw [mem_arrangementCPWLSubmodule_iff, isArrangementCompatible_iff] at hf₁ hf₂ ⊢
  refine ⟨hf₁.1.inf hf₂.1, fun F ↦ ?_⟩
  rcases hcomp F with h12 | h21
  · obtain ⟨g₁, hg₁⟩ := hf₁.2 F
    exact ⟨g₁, fun x hx ↦ (min_eq_left (h12 x hx)).trans (hg₁ hx)⟩
  · obtain ⟨g₂, hg₂⟩ := hf₂.2 F
    exact ⟨g₂, fun x hx ↦ (min_eq_right (h21 x hx)).trans (hg₂ hx)⟩

/-- Hidden-neuron characterization of `IsConformingReLUNetwork`: checking hidden ReLU activations
suffices for all output neurons to be compatible via Proposition 6.4 affine closure. -/
theorem isConformingReLUNetwork_of_hidden {ι : Type*} {n dMid dOut : ℕ}
    {A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ} {prev : ReLUNetwork n dMid}
    (hprev : IsConformingReLUNetwork A prev)
    (hact : ∀ i, IsArrangementCompatible A (fun x ↦ max 0 (prev.eval x i)))
    (L : (Fin dMid → ℝ) →ᴬ[ℝ] (Fin dOut → ℝ)) :
    IsConformingReLUNetwork A (.compReLU prev L) := by
  refine ⟨hprev, hact, fun j ↦ ?_⟩
  let Lj : (Fin dMid → ℝ) →ᴬ[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin dOut ↦ ℝ) j).toContinuousAffineMap.comp L
  exact (mem_arrangementCPWLSubmodule_iff A _).mp <|
    isArrangementCompatible_affine_comp (f := fun x i ↦ max 0 (prev.eval x i))
      (fun i ↦ (mem_arrangementCPWLSubmodule_iff A _).mpr (hact i)) Lj

/-- Corollary 6.5 (ReLU networks): every output coordinate of an `A`-conforming ReLU network
belongs to `arrangementCPWLSubmodule A`. -/
theorem ReLUNetwork.eval_mem_arrangementCPWLSubmodule {ι : Type*} {n dOut : ℕ}
    {A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ} {net : ReLUNetwork n dOut}
    (hnet : IsConformingReLUNetwork A net) (j : Fin dOut) :
    (fun x ↦ net.eval x j) ∈ arrangementCPWLSubmodule A := by
  cases net with
  | affine L => exact (mem_arrangementCPWLSubmodule_iff A _).mpr (hnet j)
  | compReLU prev L => exact (mem_arrangementCPWLSubmodule_iff A _).mpr (hnet.2.2 j)

/-- Corollary 6.5 deduced from hidden ReLU neuron compatibility and affine closure. -/
theorem ReLUNetwork.compReLU_eval_mem_arrangementCPWLSubmodule {ι : Type*} {n dMid dOut : ℕ}
    {A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ} {prev : ReLUNetwork n dMid}
    (hprev : IsConformingReLUNetwork A prev)
    (hact : ∀ i, IsArrangementCompatible A (fun x ↦ max 0 (prev.eval x i)))
    (L : (Fin dMid → ℝ) →ᴬ[ℝ] (Fin dOut → ℝ)) (j : Fin dOut) :
    (fun x ↦ (ReLUNetwork.compReLU prev L).eval x j) ∈ arrangementCPWLSubmodule A :=
  ReLUNetwork.eval_mem_arrangementCPWLSubmodule
    (isConformingReLUNetwork_of_hidden hprev hact L) j

/-- Corollary 6.5 (Maxout networks): every output coordinate of an `A`-conforming maxout network
belongs to `arrangementCPWLSubmodule A`. -/
theorem MaxoutNetwork.eval_mem_arrangementCPWLSubmodule {ι : Type*} {n dOut : ℕ}
    {A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ} {net : MaxoutNetwork n dOut}
    (hnet : IsConformingMaxoutNetwork A net) (j : Fin dOut) :
    (fun x ↦ net.eval x j) ∈ arrangementCPWLSubmodule A := by
  cases net with
  | affine L => exact (mem_arrangementCPWLSubmodule_iff A _).mpr (hnet j)
  | compMaxout prev units => exact (mem_arrangementCPWLSubmodule_iff A _).mpr (hnet.2 j)

end ClosureOperations

end Papers.arxiv_2604_02480

end
