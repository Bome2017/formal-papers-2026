module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lakhdar Remaki, "RBF Kernel Parameter
   Formula for Data Classification Methods", arXiv:2604.01258 (v1),
   https://arxiv.org/abs/2604.01258. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# RBF Kernel Feature-Space Diameter and Inter-Class Distance Geometry

Formalizes the definitions, notations, and feature-space diameter and inter-class distance
identities from Section 2.1 and Section 3 of Lakhdar Remaki, *RBF Kernel Parameter Formula for
Data Classification Methods* (`arXiv:2604.01258v1`, `RBF-arxive-v2.tex`).

## Main declarations

* `rbfKernel` and `gaussianKernel`: Radial Basis Function (RBF) kernel
  $K_\gamma(x, y) = \exp(-\gamma\,\mathrm{dist}(x, y)^2)$ and Gaussian parameterization
  $K_\sigma(x, y) = \exp(-\mathrm{dist}(x, y)^2 / (2\sigma^2))$, together with their exact
  reparameterization identity `gaussianKernel_eq_rbfKernel` for $\gamma = (2\sigma^2)^{-1}$.
* `IsRBFFeatureMap`: predicate asserting that a map $\Phi : X \to H$ into a real inner product
  space realizes the RBF kernel via $\langle \Phi(x), \Phi(y) \rangle = K_\gamma(x, y)$.
* `dist_featureMap_sq` and `dist_featureMap`: exact identity
  $\|\Phi(x) - \Phi(y)\|^2 = 2 - 2\exp(-\gamma\,\mathrm{dist}(x, y)^2)$.
* `setDist`: minimum distance between two subsets of a metric space, characterized via
  `Metric.infDist` and `Finset.inf'` on nonempty finite subsets.
* `featureDiam_sq_eq` and `featureSetDist_sq_eq`: exact transformations
  $\overline{D}_k(\gamma)^2 = 2 - 2\exp(-\gamma D_k^2)$ and
  $\overline{d}_{l,k}(\gamma)^2 = 2 - 2\exp(-\gamma d_{l,k}^2)$ of finite class diameters and
  inter-class distances under an RBF feature map.
* `maxSetDiam`, `minSetDist`, `maxFeatureDiam_sq_eq`, and `minFeatureDist_sq_eq`:
  extremal class diameter and off-diagonal inter-class distance formulas across finitely many
  nonempty classes.

## Source correspondence

* `RBF-arxive-v2.tex`, Section 2.1 (Equation (6)) and Section 3.1–3.2 (Equation (11)).
-/

public section

namespace Papers.arxiv_2604_01258

open InnerProductSpace

section Kernels

variable {X : Type*} [PseudoMetricSpace X]

/-- The Radial Basis Function (RBF) kernel $K_\gamma(x, y) = \exp(-\gamma\,\mathrm{dist}(x, y)^2)$
on a pseudometric space. -/
@[expose] noncomputable def rbfKernel (γ : ℝ) (x y : X) : ℝ :=
  Real.exp (-γ * dist x y ^ 2)

theorem rbfKernel_def (γ : ℝ) (x y : X) :
    rbfKernel γ x y = Real.exp (-γ * dist x y ^ 2) := rfl

@[simp]
theorem rbfKernel_self (γ : ℝ) (x : X) : rbfKernel γ x x = 1 := by
  simp [rbfKernel_def]

theorem rbfKernel_symm (γ : ℝ) (x y : X) : rbfKernel γ x y = rbfKernel γ y x := by
  simp [rbfKernel_def, dist_comm]

theorem rbfKernel_pos (γ : ℝ) (x y : X) : 0 < rbfKernel γ x y :=
  Real.exp_pos _

theorem rbfKernel_le_one {γ : ℝ} (hγ : 0 ≤ γ) (x y : X) : rbfKernel γ x y ≤ 1 := by
  rw [rbfKernel_def, Real.exp_le_one_iff]
  nlinarith [sq_nonneg (dist x y)]

/-- Gaussian parameterization of the RBF kernel,
$K_\sigma(x, y) = \exp(-\mathrm{dist}(x, y)^2 / (2\sigma^2))$. -/
@[expose] noncomputable def gaussianKernel (σ : ℝ) (x y : X) : ℝ :=
  Real.exp (-(dist x y ^ 2) / (2 * σ ^ 2))

theorem gaussianKernel_def (σ : ℝ) (x y : X) :
    gaussianKernel σ x y = Real.exp (-(dist x y ^ 2) / (2 * σ ^ 2)) := rfl

/-- Reparameterization equivalence between `gaussianKernel σ` and `rbfKernel (1 / (2 * σ ^ 2))`
for any nonzero bandwidth $\sigma \ne 0$. -/
theorem gaussianKernel_eq_rbfKernel {σ : ℝ} (hσ : σ ≠ 0) (x y : X) :
    gaussianKernel σ x y = rbfKernel (1 / (2 * σ ^ 2)) x y := by
  rw [gaussianKernel_def, rbfKernel_def]
  congr 1
  field_simp [hσ]

end Kernels

section FeatureMap

variable {X H : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A map $\Phi : X \to H$ into a real inner product space realizes the RBF kernel with parameter
$\gamma$ when $\langle \Phi(x), \Phi(y) \rangle = K_\gamma(x, y)$ for all $x, y \in X$. -/
@[expose] def IsRBFFeatureMap (γ : ℝ) (Φ : X → H) : Prop :=
  ∀ x y : X, ⟪Φ x, Φ y⟫_ℝ = rbfKernel γ x y

@[simp]
theorem isRBFFeatureMap_iff (γ : ℝ) (Φ : X → H) :
    IsRBFFeatureMap γ Φ ↔ ∀ x y : X, ⟪Φ x, Φ y⟫_ℝ = rbfKernel γ x y := Iff.rfl

theorem IsRBFFeatureMap.norm_sq_eq_one {γ : ℝ} {Φ : X → H} (hΦ : IsRBFFeatureMap γ Φ) (x : X) :
    ‖Φ x‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, hΦ x x, rbfKernel_self]

/-- Squared feature-space distance identity (Section 3.2):
$\|\Phi(x) - \Phi(y)\|^2 = 2 - 2\exp(-\gamma\,\mathrm{dist}(x, y)^2)$. -/
theorem dist_featureMap_sq {γ : ℝ} {Φ : X → H} (hΦ : IsRBFFeatureMap γ Φ) (x y : X) :
    dist (Φ x) (Φ y) ^ 2 = 2 - 2 * Real.exp (-γ * dist x y ^ 2) := by
  rw [dist_eq_norm, norm_sub_sq_real, hΦ.norm_sq_eq_one x, hΦ.norm_sq_eq_one y,
    hΦ x y, rbfKernel_def]
  ring

/-- Feature-space distance identity:
$\|\Phi(x) - \Phi(y)\| = \sqrt{2 - 2\exp(-\gamma\,\mathrm{dist}(x, y)^2)}$. -/
theorem dist_featureMap {γ : ℝ} {Φ : X → H} (hΦ : IsRBFFeatureMap γ Φ) (x y : X) :
    dist (Φ x) (Φ y) = Real.sqrt (2 - 2 * Real.exp (-γ * dist x y ^ 2)) := by
  rw [← dist_featureMap_sq hΦ x y, Real.sqrt_sq dist_nonneg]

/-- Monotonicity of $t \mapsto 2 - 2\exp(-\gamma t^2)$ on $[0, \infty)$ for $\gamma \ge 0$. -/
theorem rbfSqChord_mono {γ t₁ t₂ : ℝ} (hγ : 0 ≤ γ) (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) :
    2 - 2 * Real.exp (-γ * t₁ ^ 2) ≤ 2 - 2 * Real.exp (-γ * t₂ ^ 2) := by
  have hsq : t₁ ^ 2 ≤ t₂ ^ 2 := by nlinarith
  have hexp : Real.exp (-γ * t₂ ^ 2) ≤ Real.exp (-γ * t₁ ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  linarith

end FeatureMap

section SetGeometry

variable {X : Type*} [PseudoMetricSpace X]

/-- Minimum pairwise distance $\mathrm{dist}(A, B) = \inf_{x \in A, y \in B} \mathrm{dist}(x, y)$
between two subsets of a pseudometric space, expressed via `Metric.infDist`. -/
@[expose] noncomputable def setDist (A B : Set X) : ℝ :=
  ⨅ x : A, Metric.infDist (x : X) B

theorem setDist_def (A B : Set X) :
    setDist A B = ⨅ x : A, Metric.infDist (x : X) B := rfl

@[simp]
theorem setDist_empty_left (B : Set X) : setDist ∅ B = 0 := by
  simp [setDist_def]

@[simp]
theorem setDist_empty_right (A : Set X) : setDist A ∅ = 0 := by
  simp [setDist_def, Metric.infDist_empty]

theorem setDist_nonneg (A B : Set X) : 0 ≤ setDist A B := by
  rw [setDist_def]
  exact Real.iInf_nonneg fun _ => Metric.infDist_nonneg

theorem setDist_le_dist_of_mem {A B : Set X} {x y : X} (hx : x ∈ A) (hy : y ∈ B) :
    setDist A B ≤ dist x y := by
  have hbdd : BddBelow (Set.range fun a : A => Metric.infDist (a : X) B) :=
    ⟨0, Set.forall_mem_range.mpr fun _ => Metric.infDist_nonneg⟩
  calc
    setDist A B ≤ Metric.infDist x B := ciInf_le hbdd ⟨x, hx⟩
    _ ≤ dist x y := Metric.infDist_le_dist_of_mem hy

theorem le_setDist {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) {r : ℝ}
    (hr : ∀ x ∈ A, ∀ y ∈ B, r ≤ dist x y) :
    r ≤ setDist A B := by
  have : Nonempty A := hA.to_subtype
  rw [setDist_def]
  refine le_ciInf fun a => ?_
  rw [Metric.le_infDist hB]
  exact fun y hy => hr a.1 a.2 y hy

/-- On a nonempty finite set `s : Finset X`, `Metric.diam (s : Set X)` equals the finite maximum
of pairwise distances over `s ×ˢ s`. -/
theorem finset_diam_eq_sup' (s : Finset X) (hs : s.Nonempty) :
    Metric.diam (s : Set X) =
      (s ×ˢ s).sup' (hs.product hs) (fun p => dist p.1 p.2) := by
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le_of_nonempty hs fun x hx y hy => ?_
    exact Finset.le_sup' (f := fun p : X × X => dist p.1 p.2)
      ((Finset.mem_product (s := s) (t := s) (p := (x, y))).mpr ⟨hx, hy⟩)
  · refine Finset.sup'_le _ _ fun p hp => ?_
    rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
    exact Metric.dist_le_diam_of_mem s.finite_toSet.isBounded hx hy

/-- On two nonempty finite sets `A B : Finset X`, `setDist (A : Set X) (B : Set X)` equals the
finite minimum of pairwise distances over `A ×ˢ B`. -/
theorem finset_setDist_eq_inf' (A B : Finset X) (hA : A.Nonempty) (hB : B.Nonempty) :
    setDist (A : Set X) (B : Set X) =
      (A ×ˢ B).inf' (hA.product hB) (fun p => dist p.1 p.2) := by
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun p hp => ?_
    rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
    exact setDist_le_dist_of_mem hx hy
  · refine le_setDist hA hB fun x hx y hy => ?_
    exact Finset.inf'_le (f := fun p : X × X => dist p.1 p.2)
      ((Finset.mem_product (s := A) (t := B) (p := (x, y))).mpr ⟨hx, hy⟩)

/-- Feature-space diameter identity for a nonempty finite class $C_k$ (Section 3.2):
$\overline{D}_k(\gamma)^2 = 2 - 2\exp(-\gamma D_k^2)$. -/
theorem featureDiam_sq_eq {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {γ : ℝ} (hγ : 0 ≤ γ) {Φ : X → H} (hΦ : IsRBFFeatureMap γ Φ)
    (C : Finset X) (hC : C.Nonempty) :
    Metric.diam (Φ '' (C : Set X)) ^ 2 =
      2 - 2 * Real.exp (-γ * Metric.diam (C : Set X) ^ 2) := by
  set D := Metric.diam (C : Set X)
  set Dbar := Metric.diam (Φ '' (C : Set X))
  have hD_nonneg : 0 ≤ D := Metric.diam_nonneg
  have hDbar_nonneg : 0 ≤ Dbar := Metric.diam_nonneg
  have hImg_ne : (Φ '' (C : Set X)).Nonempty := hC.to_set.image Φ
  have h_upper : Dbar ^ 2 ≤ 2 - 2 * Real.exp (-γ * D ^ 2) := by
    have h_rhs_nonneg : 0 ≤ 2 - 2 * Real.exp (-γ * D ^ 2) := by
      have : Real.exp (-γ * D ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg D])
      linarith
    have hDbar_le : Dbar ≤ Real.sqrt (2 - 2 * Real.exp (-γ * D ^ 2)) := by
      refine Metric.diam_le_of_forall_dist_le_of_nonempty hImg_ne ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [dist_featureMap hΦ x y]
      refine Real.sqrt_le_sqrt (rbfSqChord_mono hγ dist_nonneg ?_)
      exact Metric.dist_le_diam_of_mem C.finite_toSet.isBounded hx hy
    calc
      Dbar ^ 2 ≤ Real.sqrt (2 - 2 * Real.exp (-γ * D ^ 2)) ^ 2 :=
        pow_le_pow_left₀ hDbar_nonneg hDbar_le 2
      _ = 2 - 2 * Real.exp (-γ * D ^ 2) := Real.sq_sqrt h_rhs_nonneg
  have h_lower : 2 - 2 * Real.exp (-γ * D ^ 2) ≤ Dbar ^ 2 := by
    have h_sup : D = (C ×ˢ C).sup' (hC.product hC) (fun p => dist p.1 p.2) :=
      finset_diam_eq_sup' C hC
    obtain ⟨p, hp, hDp⟩ :=
      Finset.exists_mem_eq_sup' (hC.product hC) (fun p : X × X => dist p.1 p.2)
    rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
    have hDp_eq : D = dist p.1 p.2 := h_sup.trans hDp
    rw [hDp_eq, ← dist_featureMap_sq hΦ p.1 p.2]
    refine pow_le_pow_left₀ dist_nonneg ?_ 2
    exact Metric.dist_le_diam_of_mem (C.finite_toSet.image Φ).isBounded
      (Set.mem_image_of_mem Φ hx) (Set.mem_image_of_mem Φ hy)
  exact le_antisymm h_upper h_lower

/-- Feature-space inter-class distance identity for two nonempty finite classes $C_l, C_k$
(Section 3.2): $\overline{d}_{l,k}(\gamma)^2 = 2 - 2\exp(-\gamma d_{l,k}^2)$. -/
theorem featureSetDist_sq_eq {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {γ : ℝ} (hγ : 0 ≤ γ) {Φ : X → H} (hΦ : IsRBFFeatureMap γ Φ)
    (A B : Finset X) (hA : A.Nonempty) (hB : B.Nonempty) :
    setDist (Φ '' (A : Set X)) (Φ '' (B : Set X)) ^ 2 =
      2 - 2 * Real.exp (-γ * setDist (A : Set X) (B : Set X) ^ 2) := by
  set d := setDist (A : Set X) (B : Set X)
  set dbar := setDist (Φ '' (A : Set X)) (Φ '' (B : Set X))
  have hd_nonneg : 0 ≤ d := setDist_nonneg _ _
  have hdbar_nonneg : 0 ≤ dbar := setDist_nonneg _ _
  have h_lower : 2 - 2 * Real.exp (-γ * d ^ 2) ≤ dbar ^ 2 := by
    have h_lhs_nonneg : 0 ≤ 2 - 2 * Real.exp (-γ * d ^ 2) := by
      have : Real.exp (-γ * d ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg d])
      linarith
    have h_le_dbar : Real.sqrt (2 - 2 * Real.exp (-γ * d ^ 2)) ≤ dbar := by
      refine le_setDist (hA.to_set.image Φ) (hB.to_set.image Φ) ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [dist_featureMap hΦ x y]
      refine Real.sqrt_le_sqrt (rbfSqChord_mono hγ hd_nonneg ?_)
      exact setDist_le_dist_of_mem hx hy
    calc
      2 - 2 * Real.exp (-γ * d ^ 2) =
          Real.sqrt (2 - 2 * Real.exp (-γ * d ^ 2)) ^ 2 := (Real.sq_sqrt h_lhs_nonneg).symm
      _ ≤ dbar ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h_le_dbar 2
  have h_upper : dbar ^ 2 ≤ 2 - 2 * Real.exp (-γ * d ^ 2) := by
    have h_inf : d = (A ×ˢ B).inf' (hA.product hB) (fun p => dist p.1 p.2) :=
      finset_setDist_eq_inf' A B hA hB
    obtain ⟨p, hp, hdp⟩ :=
      Finset.exists_mem_eq_inf' (hA.product hB) (fun p : X × X => dist p.1 p.2)
    rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
    have hdp_eq : d = dist p.1 p.2 := h_inf.trans hdp
    rw [hdp_eq, ← dist_featureMap_sq hΦ p.1 p.2]
    refine pow_le_pow_left₀ hdbar_nonneg ?_ 2
    exact setDist_le_dist_of_mem (Set.mem_image_of_mem Φ hx) (Set.mem_image_of_mem Φ hy)
  exact le_antisymm h_upper h_lower

end SetGeometry

section DistinctPairs

/-- Finset of distinct class index pairs $(l, k)$ with $l \ne k$. -/
@[expose] def distinctClassPairs (ι : Type*) [Fintype ι] : Finset (ι × ι) :=
  Finset.univ.offDiag

variable {ι : Type*} [Fintype ι]

@[simp]
theorem mem_distinctClassPairs {p : ι × ι} :
    p ∈ distinctClassPairs ι ↔ p.1 ≠ p.2 := by
  simp [distinctClassPairs]

theorem distinctClassPairs_nonempty [Nontrivial ι] :
    (distinctClassPairs ι).Nonempty := by
  obtain ⟨l, k, hlk⟩ := exists_pair_ne ι
  exact ⟨(l, k), mem_distinctClassPairs.mpr hlk⟩

end DistinctPairs

section MultiClassExtrema

variable {X ι : Type*} [PseudoMetricSpace X] [Fintype ι]

/-- Maximum intra-class diameter $D_{\max} = \max_{k} \mathrm{diam}(S_k)$ over a nonempty
finite family of sets. -/
@[expose] noncomputable def maxSetDiam [Nonempty ι] (S : ι → Set X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k => Metric.diam (S k))

theorem maxSetDiam_nonneg [Nonempty ι] (S : ι → Set X) : 0 ≤ maxSetDiam S := by
  obtain ⟨k₀⟩ := ‹Nonempty ι›
  exact le_trans Metric.diam_nonneg
    (Finset.le_sup' (f := fun k => Metric.diam (S k)) (Finset.mem_univ k₀))

/-- Maximum feature-space class diameter $\overline{D}_{\max}(\gamma) =
\max_k \overline{D}_k(\gamma)$ satisfies
$\overline{D}_{\max}(\gamma)^2 = 2 - 2\exp(-\gamma D_{\max}^2)$ (Section 3.2). -/
theorem maxFeatureDiam_sq_eq [Nonempty ι] {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {γ : ℝ} (hγ : 0 ≤ γ) {Φ : X → H} (hΦ : IsRBFFeatureMap γ Φ)
    (C : ι → Finset X) (hC : ∀ k, (C k).Nonempty) :
    maxSetDiam (fun k => Φ '' (C k : Set X)) ^ 2 =
      2 - 2 * Real.exp (-γ * maxSetDiam (fun k => (C k : Set X)) ^ 2) := by
  set Dmax := maxSetDiam (fun k => (C k : Set X))
  set DbarMax := maxSetDiam (fun k => Φ '' (C k : Set X))
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun k => Metric.diam (C k : Set X))
  have hDmax : Dmax = Metric.diam (C k₀ : Set X) := hk₀
  have h_upper : DbarMax ^ 2 ≤ 2 - 2 * Real.exp (-γ * Dmax ^ 2) := by
    have h_rhs_nonneg : 0 ≤ 2 - 2 * Real.exp (-γ * Dmax ^ 2) := by
      have : Real.exp (-γ * Dmax ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg Dmax])
      linarith
    have hle : DbarMax ≤ Real.sqrt (2 - 2 * Real.exp (-γ * Dmax ^ 2)) := by
      refine Finset.sup'_le _ _ fun k _ => ?_
      have hk_sq : Metric.diam (Φ '' (C k : Set X)) ^ 2 =
          2 - 2 * Real.exp (-γ * Metric.diam (C k : Set X) ^ 2) :=
        featureDiam_sq_eq hγ hΦ (C k) (hC k)
      have hk_mono : 2 - 2 * Real.exp (-γ * Metric.diam (C k : Set X) ^ 2) ≤
          2 - 2 * Real.exp (-γ * Dmax ^ 2) :=
        rbfSqChord_mono hγ Metric.diam_nonneg
          (Finset.le_sup' (f := fun j => Metric.diam (C j : Set X)) (Finset.mem_univ k))
      rw [← Real.sqrt_sq Metric.diam_nonneg, hk_sq]
      exact Real.sqrt_le_sqrt hk_mono
    calc
      DbarMax ^ 2 ≤ Real.sqrt (2 - 2 * Real.exp (-γ * Dmax ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (maxSetDiam_nonneg _) hle 2
      _ = 2 - 2 * Real.exp (-γ * Dmax ^ 2) := Real.sq_sqrt h_rhs_nonneg
  have h_lower : 2 - 2 * Real.exp (-γ * Dmax ^ 2) ≤ DbarMax ^ 2 := by
    rw [hDmax, ← featureDiam_sq_eq hγ hΦ (C k₀) (hC k₀)]
    refine pow_le_pow_left₀ Metric.diam_nonneg ?_ 2
    exact Finset.le_sup' (f := fun k => Metric.diam (Φ '' (C k : Set X)))
      (Finset.mem_univ k₀)
  exact le_antisymm h_upper h_lower

/-- Minimum inter-class distance $d_{\min} = \min_{l \ne k} d_{l,k}$ across distinct classes. -/
@[expose] noncomputable def minSetDist [Nontrivial ι] (S : ι → Set X) : ℝ :=
  (distinctClassPairs ι).inf' distinctClassPairs_nonempty
    (fun p => setDist (S p.1) (S p.2))

theorem minSetDist_nonneg [Nontrivial ι] (S : ι → Set X) :
    0 ≤ minSetDist S := by
  refine Finset.le_inf' _ _ fun p _ => setDist_nonneg _ _

theorem minSetDist_le [Nontrivial ι] (S : ι → Set X) {p : ι × ι}
    (hp : p ∈ distinctClassPairs ι) : minSetDist S ≤ setDist (S p.1) (S p.2) := by
  rw [minSetDist]
  exact Finset.inf'_le _ hp

/-- Minimum feature-space inter-class distance $\overline{d}_{\min}(\gamma) = \min_{l \ne k}
\overline{d}_{l,k}(\gamma)$ satisfies Equation (11):
$\overline{d}_{\min}(\gamma)^2 = 2 - 2\exp(-\gamma d_{\min}^2)$. -/
theorem minFeatureDist_sq_eq [Nontrivial ι] {H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] {γ : ℝ} (hγ : 0 ≤ γ)
    {Φ : X → H} (hΦ : IsRBFFeatureMap γ Φ) (C : ι → Finset X) (hC : ∀ k, (C k).Nonempty) :
    minSetDist (fun k => Φ '' (C k : Set X)) ^ 2 =
      2 - 2 * Real.exp (-γ * minSetDist (fun k => (C k : Set X)) ^ 2) := by
  obtain ⟨p₀, hp₀, hp₀_eq⟩ := Finset.exists_mem_eq_inf' distinctClassPairs_nonempty
    (fun p => setDist (C p.1 : Set X) (C p.2 : Set X))
  have hdmin : minSetDist (fun k => (C k : Set X)) =
      setDist (C p₀.1 : Set X) (C p₀.2 : Set X) := hp₀_eq
  have h_lower : 2 - 2 * Real.exp (-γ * minSetDist (fun k => (C k : Set X)) ^ 2) ≤
      minSetDist (fun k => Φ '' (C k : Set X)) ^ 2 := by
    have h_lhs_nonneg : 0 ≤ 2 - 2 * Real.exp (-γ * minSetDist (fun k => (C k : Set X)) ^ 2) := by
      have : Real.exp (-γ * minSetDist (fun k => (C k : Set X)) ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (minSetDist (fun k => (C k : Set X)))])
      linarith
    have hle : Real.sqrt (2 - 2 * Real.exp (-γ * minSetDist (fun k => (C k : Set X)) ^ 2)) ≤
        minSetDist (fun k => Φ '' (C k : Set X)) := by
      refine Finset.le_inf' _ _ fun p hp => ?_
      have hp_sq : setDist (Φ '' (C p.1 : Set X)) (Φ '' (C p.2 : Set X)) ^ 2 =
          2 - 2 * Real.exp (-γ * setDist (C p.1 : Set X) (C p.2 : Set X) ^ 2) :=
        featureSetDist_sq_eq hγ hΦ (C p.1) (C p.2) (hC p.1) (hC p.2)
      have hp_mono : 2 - 2 * Real.exp (-γ * minSetDist (fun k => (C k : Set X)) ^ 2) ≤
          2 - 2 * Real.exp (-γ * setDist (C p.1 : Set X) (C p.2 : Set X) ^ 2) :=
        rbfSqChord_mono hγ (minSetDist_nonneg _) (minSetDist_le _ hp)
      rw [← Real.sqrt_sq (setDist_nonneg _ _), hp_sq]
      exact Real.sqrt_le_sqrt hp_mono
    calc
      2 - 2 * Real.exp (-γ * minSetDist (fun k => (C k : Set X)) ^ 2) =
          Real.sqrt (2 - 2 * Real.exp (-γ * minSetDist (fun k => (C k : Set X)) ^ 2)) ^ 2 :=
        (Real.sq_sqrt h_lhs_nonneg).symm
      _ ≤ minSetDist (fun k => Φ '' (C k : Set X)) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  have h_upper : minSetDist (fun k => Φ '' (C k : Set X)) ^ 2 ≤
      2 - 2 * Real.exp (-γ * minSetDist (fun k => (C k : Set X)) ^ 2) := by
    rw [hdmin, ← featureSetDist_sq_eq hγ hΦ (C p₀.1) (C p₀.2) (hC p₀.1) (hC p₀.2)]
    exact pow_le_pow_left₀ (minSetDist_nonneg _) (minSetDist_le _ hp₀) 2
  exact le_antisymm h_upper h_lower

end MultiClassExtrema

end Papers.arxiv_2604_01258
