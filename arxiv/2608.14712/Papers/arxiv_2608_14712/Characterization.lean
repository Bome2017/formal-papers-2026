module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marios Papamichalis, Regina Ruane, "Which
   Question Is Your Attention Metric Answering? Attention Rows as Compositional Data",
   arXiv:2608.14712 (v1), https://arxiv.org/abs/2608.14712. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_14712.SimplexGeometry
public import Papers.arxiv_2608_14712.SinkDecomposition

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Basic.Real.Basic

/-!
# Axiomatic Characterization of the Aitchison Distance

Formalizes the five-axiom characterization of the Aitchison metric $d_A$ on the open $D$-part
simplex $\mathcal{S}^D$ (`thm:characterization`) together with the $\ell_1$-CLR tightness example
(`rem:l1`) showing that the parallelogram law (A4) is independent of (A1)–(A3) and (A5).

## Main declarations

* `IsSimplexMetric`, `IsPerturbInvariant`, `IsPowerHomog`, `IsParallelogramLaw`,
  `IsPermInvariant`: axioms (A1)–(A5) for dissimilarities $\delta : \mathcal{S}^D \to
  \mathcal{S}^D \to \mathbb{R}$.
* `permHyperplane`: orthogonal coordinate-permutation representation $Q_\sigma$ on
  `sumZeroHyperplane D`, proved irreducible over $\mathbb{R}$ via
  `permHyperplane_irreducible`.
* `aitchison_characterization`, `aitchison_characterization_iff`: for $2 \le D$, $\delta$
  satisfies (A1)–(A5) if and only if $\delta = \kappa d_A$ for a unique $\kappa > 0$; also
  `scale_dA_satisfies_axioms` for all $1 \le D$ and `simplexMetric_eq_scale_dA_dim_one` at $D = 1$.
* `dAOne`, `dAOne_satisfies_A1_A2_A3_A5`, `dAOne_not_isParallelogramLaw`, `l1_clr_tightness`:
  the $\ell_1$-CLR metric $d_{A,1}(p, q) = \|\mathrm{clr}(p) - \mathrm{clr}(q)\|_1$ satisfies
  (A1)–(A3) and (A5) for all $1 \le D$, yet fails (A4) for all $3 \le D$.

## Source correspondence

Formalizes `thm:characterization` (`main.tex:189-198`, `appendix.tex:1347-1529`), the $D = 1$
degeneracy note (`appendix.tex:680-681, 1494-1495`), and `rem:l1` (`appendix.tex:1815-1818`) in
`arXiv:2608.14712v1`.

## Formalization notes

None in `thm:characterization` or `rem:l1` (the quotient variant `lem:quotient` in `appendix.tex`
is treated separately in `QuotientCharacterization.lean`).
-/

public section

namespace Papers.arxiv_2608_14712

open scoped InnerProductSpace

/-! ### Axioms (A1)–(A5) for compositional dissimilarities -/

/-- Axiom (A1): $\delta$ is a metric on `OpenSimplex D` (`main.tex:192`,
`appendix.tex:1355-1356`). -/
def IsSimplexMetric {D : ℕ} (δ : OpenSimplex D → OpenSimplex D → ℝ) : Prop :=
  (∀ p q, 0 ≤ δ p q) ∧
  (∀ p q, δ p q = 0 ↔ p = q) ∧
  (∀ p q, δ p q = δ q p) ∧
  (∀ p q r, δ p r ≤ δ p q + δ q r)

/-- Unfolding characterization for `IsSimplexMetric`. -/
@[simp]
theorem isSimplexMetric_iff {D : ℕ} (δ : OpenSimplex D → OpenSimplex D → ℝ) :
    IsSimplexMetric δ ↔
      (∀ p q, 0 ≤ δ p q) ∧
      (∀ p q, δ p q = 0 ↔ p = q) ∧
      (∀ p q, δ p q = δ q p) ∧
      (∀ p q r, δ p r ≤ δ p q + δ q r) :=
  Iff.rfl

/-- Self-distance vanishes for any `IsSimplexMetric`. -/
theorem IsSimplexMetric.self {D : ℕ} {δ : OpenSimplex D → OpenSimplex D → ℝ}
    (h : IsSimplexMetric δ) (p : OpenSimplex D) : δ p p = 0 :=
  (h.2.1 p p).mpr rfl

/-- Axiom (A2): perturbation invariance $\delta(c \oplus p, c \oplus q) = \delta(p, q)$
(`main.tex:193`, `appendix.tex:1356-1357`). -/
def IsPerturbInvariant {D : ℕ} (δ : OpenSimplex D → OpenSimplex D → ℝ) : Prop :=
  ∀ c p q : OpenSimplex D, δ (perturb c p) (perturb c q) = δ p q

/-- Unfolding characterization for `IsPerturbInvariant`. -/
@[simp]
theorem isPerturbInvariant_iff {D : ℕ} (δ : OpenSimplex D → OpenSimplex D → ℝ) :
    IsPerturbInvariant δ ↔ ∀ c p q : OpenSimplex D, δ (perturb c p) (perturb c q) = δ p q :=
  Iff.rfl

/-- Axiom (A3): powering homogeneity
$\delta(\alpha \odot p, \alpha \odot q) = |\alpha| \delta(p, q)$
(`main.tex:194`, `appendix.tex:1358-1359`). -/
def IsPowerHomog {D : ℕ} (δ : OpenSimplex D → OpenSimplex D → ℝ) : Prop :=
  ∀ (α : ℝ) (p q : OpenSimplex D), δ (powering α p) (powering α q) = |α| * δ p q

/-- Unfolding characterization for `IsPowerHomog`. -/
@[simp]
theorem isPowerHomog_iff {D : ℕ} (δ : OpenSimplex D → OpenSimplex D → ℝ) :
    IsPowerHomog δ ↔
      ∀ (α : ℝ) (p q : OpenSimplex D), δ (powering α p) (powering α q) = |α| * δ p q :=
  Iff.rfl

/-- Axiom (A4): parallelogram law $N(v \oplus w)^2 + N(v \ominus w)^2 = 2 N(v)^2 + 2 N(w)^2$ with
$N(v) = \delta(v, e_D)$ (`main.tex:195`, `appendix.tex:1359-1360`). -/
def IsParallelogramLaw {D : ℕ} (δ : OpenSimplex D → OpenSimplex D → ℝ) (hD : 1 ≤ D) : Prop :=
  ∀ v w : OpenSimplex D,
    δ (perturb v w) (uniformComp D hD) ^ 2 +
      δ (perturb v (aitchisonInv w)) (uniformComp D hD) ^ 2 =
      2 * δ v (uniformComp D hD) ^ 2 + 2 * δ w (uniformComp D hD) ^ 2

/-- Unfolding characterization for `IsParallelogramLaw`. -/
@[simp]
theorem isParallelogramLaw_iff {D : ℕ} (δ : OpenSimplex D → OpenSimplex D → ℝ) (hD : 1 ≤ D) :
    IsParallelogramLaw δ hD ↔
      ∀ v w : OpenSimplex D,
        δ (perturb v w) (uniformComp D hD) ^ 2 +
          δ (perturb v (aitchisonInv w)) (uniformComp D hD) ^ 2 =
          2 * δ v (uniformComp D hD) ^ 2 + 2 * δ w (uniformComp D hD) ^ 2 :=
  Iff.rfl

/-- Axiom (A5): permutation invariance $\delta(\sigma p, \sigma q) = \delta(p, q)$
(`main.tex:196`, `appendix.tex:1361-1362`). -/
def IsPermInvariant {D : ℕ} (δ : OpenSimplex D → OpenSimplex D → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin D)) (p q : OpenSimplex D),
    δ (permuteComp σ p) (permuteComp σ q) = δ p q

/-- Unfolding characterization for `IsPermInvariant`. -/
@[simp]
theorem isPermInvariant_iff {D : ℕ} (δ : OpenSimplex D → OpenSimplex D → ℝ) :
    IsPermInvariant δ ↔
      ∀ (σ : Equiv.Perm (Fin D)) (p q : OpenSimplex D),
        δ (permuteComp σ p) (permuteComp σ q) = δ p q :=
  Iff.rfl

/-! ### Orthogonal permutation action and irreducibility on `sumZeroHyperplane D` -/

private noncomputable def permHyperplaneVec {D : ℕ} (σ : Equiv.Perm (Fin D))
    (x : sumZeroHyperplane D) : sumZeroHyperplane D :=
  ⟨WithLp.toLp 2 (fun i ↦ x.1 (σ⁻¹ i)), by
    rw [mem_sumZeroHyperplane_iff]
    have hcoord : (∑ i : Fin D, (WithLp.toLp 2 (fun j ↦ x.1 (σ⁻¹ j)) :
        EuclideanSpace ℝ (Fin D)) i) = ∑ i : Fin D, x.1 (σ⁻¹ i) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.toLp_apply]
    rw [hcoord]
    exact (Equiv.sum_comp σ⁻¹ (fun i ↦ x.1 i)).trans ((mem_sumZeroHyperplane_iff x.1).mp x.2)⟩

private noncomputable def permHyperplaneLinear {D : ℕ} (σ : Equiv.Perm (Fin D)) :
    sumZeroHyperplane D →ₗ[ℝ] sumZeroHyperplane D where
  toFun := permHyperplaneVec σ
  map_add' x y := by
    ext i
    simp [permHyperplaneVec, PiLp.toLp_apply]
  map_smul' c x := by
    ext i
    simp [permHyperplaneVec, PiLp.toLp_apply]

/-- Orthogonal coordinate-permutation operator $Q_\sigma$ on `sumZeroHyperplane D`, sending
$x \mapsto (x_{\sigma^{-1}(i)})_i$ (`appendix.tex:1436-1439`). -/
noncomputable def permHyperplane {D : ℕ} (σ : Equiv.Perm (Fin D)) :
    sumZeroHyperplane D ≃ₗᵢ[ℝ] sumZeroHyperplane D where
  toLinearMap := permHyperplaneLinear σ
  invFun := permHyperplaneVec σ⁻¹
  left_inv x := by
    ext i
    change x.1 (σ⁻¹ ((σ⁻¹)⁻¹ i)) = x.1 i
    rw [inv_inv, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  right_inv x := by
    ext i
    change x.1 ((σ⁻¹)⁻¹ (σ⁻¹ i)) = x.1 i
    rw [inv_inv, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  norm_map' x := by
    have hsq : ‖permHyperplaneLinear σ x‖ ^ 2 = ‖x‖ ^ 2 := by
      change ‖(permHyperplaneVec σ x).1‖ ^ 2 = ‖x.1‖ ^ 2
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simp only [permHyperplaneVec, PiLp.toLp_apply]
      exact Equiv.sum_comp σ⁻¹ (fun i ↦ x.1 i ^ 2)
    have hlhs : 0 ≤ ‖permHyperplaneLinear σ x‖ := norm_nonneg _
    have hrhs : 0 ≤ ‖x‖ := norm_nonneg x
    change ‖permHyperplaneLinear σ x‖ = ‖x‖
    nlinarith

/-- Coordinate evaluation of `permHyperplane`. -/
@[simp]
theorem permHyperplane_apply {D : ℕ} (σ : Equiv.Perm (Fin D)) (x : sumZeroHyperplane D)
    (i : Fin D) :
    (permHyperplane σ x).1 i = x.1 (σ⁻¹ i) := by
  rw [permHyperplane]
  simp [permHyperplaneLinear, permHyperplaneVec, PiLp.toLp_apply]

/-- Inverse of `permHyperplane σ` is `permHyperplane σ⁻¹`. -/
@[simp]
theorem permHyperplane_symm {D : ℕ} (σ : Equiv.Perm (Fin D)) :
    (permHyperplane σ).symm = permHyperplane σ⁻¹ := by
  ext x i
  change (permHyperplaneVec σ⁻¹ x).1 i = (permHyperplane σ⁻¹ x).1 i
  simp [permHyperplaneVec, PiLp.toLp_apply]

/-- `clr` intertwines `permuteComp σ` with `permHyperplane σ` (`appendix.tex:1441`). -/
@[simp]
theorem clr_permuteComp {D : ℕ} (σ : Equiv.Perm (Fin D)) (p : OpenSimplex D) :
    clr (permuteComp σ p) = permHyperplane σ (clr p) := by
  ext i
  rw [clr_permuteComp_apply, permHyperplane_apply]

/-- `closureExp` intertwines `permHyperplane σ` with `permuteComp σ`. -/
theorem permuteComp_closureExp {D : ℕ} (hD : 1 ≤ D) (σ : Equiv.Perm (Fin D))
    (x : sumZeroHyperplane D) :
    permuteComp σ (closureExp hD x.1) = closureExp hD (permHyperplane σ x).1 := by
  apply clr_injective
  rw [clr_permuteComp, clr_closureExp, clr_closureExp]

/-- Standard root-difference vector $e_i - e_j \in \mathcal{H}_D$. -/
private noncomputable def diffBasisVec {D : ℕ} (i j : Fin D) : sumZeroHyperplane D :=
  ⟨EuclideanSpace.single i 1 - EuclideanSpace.single j 1, by
    rw [mem_sumZeroHyperplane_iff]
    simp [PiLp.sub_apply, PiLp.single_apply]⟩

private lemma diffBasisVec_apply {D : ℕ} (i j k : Fin D) :
    (diffBasisVec i j).1 k =
      (if k = i then (1 : ℝ) else 0) - (if k = j then (1 : ℝ) else 0) := by
  simp [diffBasisVec, PiLp.sub_apply, PiLp.single_apply]

private lemma permHyperplane_diffBasisVec {D : ℕ} (σ : Equiv.Perm (Fin D)) (i j : Fin D) :
    permHyperplane σ (diffBasisVec i j) = diffBasisVec (σ i) (σ j) := by
  ext k
  rw [permHyperplane_apply, diffBasisVec_apply, diffBasisVec_apply]
  have hi : (σ⁻¹ k = i) ↔ (k = σ i) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← h, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    · rw [h, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  have hj : (σ⁻¹ k = j) ↔ (k = σ j) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← h, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    · rw [h, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  simp_rw [hi, hj]

private lemma sub_permHyperplane_swap {D : ℕ} (x : sumZeroHyperplane D) {i j : Fin D}
    (hij : i ≠ j) :
    x - permHyperplane (Equiv.swap i j) x = (x.1 i - x.1 j) • diffBasisVec i j := by
  classical
  ext k
  rw [Submodule.coe_sub, PiLp.sub_apply, permHyperplane_apply, Equiv.swap_inv,
    Submodule.coe_smul, PiLp.smul_apply, smul_eq_mul, diffBasisVec_apply]
  by_cases hki : k = i
  · subst hki
    simp [hij]
  · by_cases hkj : k = j
    · subst hkj
      simp [hij.symm]
    · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
      simp [hki, hkj]

private lemma exists_perm_map_pair {D : ℕ} {i j k l : Fin D} (hij : i ≠ j) (hkl : k ≠ l) :
    ∃ σ : Equiv.Perm (Fin D), σ i = k ∧ σ j = l := by
  classical
  let σ₁ := Equiv.swap i k
  let σ₂ := Equiv.swap (σ₁ j) l
  refine ⟨σ₂ * σ₁, ?_, ?_⟩
  · simp only [Equiv.Perm.mul_apply]
    have hik : σ₁ i = k := Equiv.swap_apply_left i k
    have hjk : σ₁ j ≠ k := fun h ↦ hij (σ₁.injective (hik.trans h.symm))
    rw [hik, Equiv.swap_apply_of_ne_of_ne hjk.symm hkl]
  · simp only [Equiv.Perm.mul_apply, σ₂, Equiv.swap_apply_left]

private lemma span_diffBasisVec_eq_top {D : ℕ} (hD : 1 ≤ D) :
    Submodule.span ℝ { v : sumZeroHyperplane D | ∃ i j : Fin D, i ≠ j ∧ v = diffBasisVec i j } =
      ⊤ := by
  rw [eq_top_iff]
  intro y _
  let i₀ : Fin D := ⟨0, hD⟩
  have hy_eq : y = ∑ i : Fin D, y.1 i • diffBasisVec i i₀ := by
    ext k
    have hsum_y : ∑ i : Fin D, y.1 i = 0 := (mem_sumZeroHyperplane_iff y.1).mp y.2
    have hcoe : (∑ i : Fin D, y.1 i • diffBasisVec i i₀).1 k =
        ∑ i : Fin D, y.1 i * (diffBasisVec i i₀).1 k := by
      rw [Submodule.coe_sum, WithLp.ofLp_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Submodule.coe_smul, PiLp.smul_apply, smul_eq_mul]
    rw [hcoe]
    simp_rw [diffBasisVec_apply, mul_sub, Finset.sum_sub_distrib]
    have hs1 : ∑ i : Fin D, y.1 i * (if k = i then (1 : ℝ) else 0) = y.1 k := by
      simp
    have hs2 : ∑ i : Fin D, y.1 i * (if k = i₀ then (1 : ℝ) else 0) = 0 := by
      by_cases hk0 : k = i₀
      · simp [hk0, hsum_y]
      · simp [hk0]
    linarith
  rw [hy_eq]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  by_cases hi : i = i₀
  · subst hi
    have h0 : diffBasisVec i₀ i₀ = 0 := by
      ext k; simp [diffBasisVec_apply]
    rw [h0, smul_zero]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, i₀, hi, rfl⟩)

/-- **Irreducibility of the coordinate-permutation representation on $\mathcal{H}_D$**
(`appendix.tex:1451-1465`): any nonzero submodule of `sumZeroHyperplane D` invariant under all
`permHyperplane σ` is `⊤`. -/
theorem permHyperplane_irreducible {D : ℕ} (hD : 1 ≤ D)
    (U : Submodule ℝ (sumZeroHyperplane D)) (hU_ne : U ≠ ⊥)
    (hU_inv : ∀ σ : Equiv.Perm (Fin D), ∀ u ∈ U, permHyperplane σ u ∈ U) :
    U = ⊤ := by
  classical
  obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_ne
  have hnot_const : ∃ i j : Fin D, i ≠ j ∧ x.1 i ≠ x.1 j := by
    by_contra! hall
    let i₀ : Fin D := ⟨0, hD⟩
    have hconst : ∀ i : Fin D, x.1 i = x.1 i₀ := fun i ↦ by
      by_cases hi : i = i₀
      · rw [hi]
      · exact hall i i₀ hi
    have hsum : ∑ i : Fin D, x.1 i = 0 := (mem_sumZeroHyperplane_iff x.1).mp x.2
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hx_i0 : x.1 i₀ = 0 := (mul_eq_zero.mp hsum).resolve_left hDne
    apply hx0
    ext i
    rw [hconst i, hx_i0, Submodule.coe_zero, PiLp.zero_apply]
  rcases hnot_const with ⟨i, j, hij, hxij⟩
  have hdiff_ij : diffBasisVec i j ∈ U := by
    have hsub_mem : x - permHyperplane (Equiv.swap i j) x ∈ U :=
      U.sub_mem hxU (hU_inv (Equiv.swap i j) x hxU)
    rw [sub_permHyperplane_swap x hij] at hsub_mem
    have hne : x.1 i - x.1 j ≠ 0 := sub_ne_zero.mpr hxij
    simpa [smul_smul, inv_mul_cancel₀ hne] using U.smul_mem (x.1 i - x.1 j)⁻¹ hsub_mem
  have hall_diff : ∀ k l : Fin D, k ≠ l → diffBasisVec k l ∈ U := by
    intro k l hkl
    obtain ⟨σ, rfl, rfl⟩ := exists_perm_map_pair hij hkl
    rw [← permHyperplane_diffBasisVec σ i j]
    exact hU_inv σ (diffBasisVec i j) hdiff_ij
  rw [eq_top_iff, ← span_diffBasisVec_eq_top hD, Submodule.span_le]
  rintro v ⟨k, l, hkl, rfl⟩
  exact hall_diff k l hkl

/-! ### Dedicated local norm wrapper for Jordan–von Neumann (`InnerProductSpace.ofNorm`) -/

private lemma delta_eq_norm_sub {D : ℕ} (hD : 1 ≤ D) {δ : OpenSimplex D → OpenSimplex D → ℝ}
    (hA2 : IsPerturbInvariant δ) (p q : OpenSimplex D) :
    δ p q = δ (perturb p (aitchisonInv q)) (uniformComp D hD) := by
  have h1 := hA2 (aitchisonInv q) p q
  have hq : perturb (aitchisonInv q) q = uniformComp D hD := by
    rw [perturb_comm, perturb_aitchisonInv]
  rw [perturb_comm (aitchisonInv q) p, hq] at h1
  exact h1.symm

/-- Dedicated private carrier wrapping `sumZeroHyperplane D` so the unknown metric $\delta$ induces
its own `NormedAddCommGroup` and `InnerProductSpace.ofNorm` without polluting `sumZeroHyperplane D`.
-/
@[ext]
private structure DeltaSpace (D : ℕ) where
  toVec : sumZeroHyperplane D

namespace DeltaSpace

private instance instAddCommGroup (D : ℕ) : AddCommGroup (DeltaSpace D) where
  add x y := ⟨x.toVec + y.toVec⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toVec⟩
  sub x y := ⟨x.toVec - y.toVec⟩
  nsmul n x := ⟨n • x.toVec⟩
  zsmul z x := ⟨z • x.toVec⟩
  add_assoc x y z := ext (add_assoc x.toVec y.toVec z.toVec)
  zero_add x := ext (zero_add x.toVec)
  add_zero x := ext (add_zero x.toVec)
  neg_add_cancel x := ext (neg_add_cancel x.toVec)
  add_comm x y := ext (add_comm x.toVec y.toVec)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.toVec y.toVec)
  nsmul_zero x := ext (zero_smul ℕ x.toVec)
  nsmul_succ n x := ext (succ_nsmul x.toVec n)
  zsmul_zero' x := ext (zero_smul ℤ x.toVec)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.toVec)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.toVec)

private instance instModule (D : ℕ) : Module ℝ (DeltaSpace D) where
  smul r x := ⟨r • x.toVec⟩
  one_smul x := ext (one_smul ℝ x.toVec)
  mul_smul r s x := ext (mul_smul r s x.toVec)
  smul_zero r := ext (smul_zero r)
  smul_add r x y := ext (smul_add r x.toVec y.toVec)
  add_smul r s x := ext (add_smul r s x.toVec)
  zero_smul x := ext (zero_smul ℝ x.toVec)

@[simp] private lemma toVec_zero {D : ℕ} : (0 : DeltaSpace D).toVec = 0 := rfl
@[simp] private lemma toVec_add {D : ℕ} (x y : DeltaSpace D) :
    (x + y).toVec = x.toVec + y.toVec := rfl
@[simp] private lemma toVec_neg {D : ℕ} (x : DeltaSpace D) : (-x).toVec = -x.toVec := rfl
@[simp] private lemma toVec_sub {D : ℕ} (x y : DeltaSpace D) :
    (x - y).toVec = x.toVec - y.toVec := rfl
@[simp] private lemma toVec_smul {D : ℕ} (r : ℝ) (x : DeltaSpace D) :
    (r • x).toVec = r • x.toVec := rfl

private lemma closureExp_zero {D : ℕ} (hD : 1 ≤ D) :
    closureExp hD (0 : sumZeroHyperplane D).1 = uniformComp D hD := by
  apply clr_injective
  rw [clr_closureExp, clr_uniformComp]

private lemma closureExp_add {D : ℕ} (hD : 1 ≤ D) (x y : sumZeroHyperplane D) :
    closureExp hD (x + y).1 = perturb (closureExp hD x.1) (closureExp hD y.1) := by
  apply clr_injective
  rw [clr_closureExp, clr_perturb, clr_closureExp, clr_closureExp]

private lemma closureExp_neg {D : ℕ} (hD : 1 ≤ D) (x : sumZeroHyperplane D) :
    closureExp hD (-x).1 = aitchisonInv (closureExp hD x.1) := by
  apply clr_injective
  rw [clr_closureExp, clr_aitchisonInv, clr_closureExp]

private lemma closureExp_sub {D : ℕ} (hD : 1 ≤ D) (x y : sumZeroHyperplane D) :
    closureExp hD (x - y).1 = perturb (closureExp hD x.1) (aitchisonInv (closureExp hD y.1)) := by
  rw [sub_eq_add_neg, closureExp_add, closureExp_neg]

private lemma closureExp_smul {D : ℕ} (hD : 1 ≤ D) (α : ℝ) (x : sumZeroHyperplane D) :
    closureExp hD (α • x).1 = powering α (closureExp hD x.1) := by
  apply clr_injective
  rw [clr_closureExp, clr_powering, clr_closureExp]

@[instance_reducible]
private noncomputable def normInst {D : ℕ} (hD : 1 ≤ D) (δ : OpenSimplex D → OpenSimplex D → ℝ) :
    Norm (DeltaSpace D) where
  norm x := δ (closureExp hD x.toVec.1) (uniformComp D hD)

private lemma core {D : ℕ} (hD : 1 ≤ D) {δ : OpenSimplex D → OpenSimplex D → ℝ}
    (hA1 : IsSimplexMetric δ) (hA2 : IsPerturbInvariant δ) (hA3 : IsPowerHomog δ) :
    @NormedSpace.Core ℝ (DeltaSpace D) _ _ _ (normInst hD δ) :=
  let _ : Norm (DeltaSpace D) := normInst hD δ
  { norm_nonneg := fun x ↦ hA1.1 _ _
    norm_smul := fun α x ↦ by
      change δ (closureExp hD (α • x.toVec).1) (uniformComp D hD) =
        ‖α‖ * δ (closureExp hD x.toVec.1) (uniformComp D hD)
      have hunif : powering α (uniformComp D hD) = uniformComp D hD := by
        apply clr_injective
        rw [clr_powering, clr_uniformComp, smul_zero]
      rw [closureExp_smul, ← hunif, hA3 α (closureExp hD x.toVec.1) (uniformComp D hD),
        Real.norm_eq_abs, hunif]
    norm_triangle := fun x y ↦ by
      change δ (closureExp hD (x.toVec + y.toVec).1) (uniformComp D hD) ≤
        δ (closureExp hD x.toVec.1) (uniformComp D hD) +
          δ (closureExp hD y.toVec.1) (uniformComp D hD)
      rw [closureExp_add]
      have htri := hA1.2.2.2 (perturb (closureExp hD x.toVec.1) (closureExp hD y.toVec.1))
        (closureExp hD y.toVec.1) (uniformComp D hD)
      have hpert :
          δ (perturb (closureExp hD x.toVec.1) (closureExp hD y.toVec.1))
            (closureExp hD y.toVec.1) =
            δ (closureExp hD x.toVec.1) (uniformComp D hD) := by
        have h := hA2 (closureExp hD y.toVec.1) (closureExp hD x.toVec.1) (uniformComp D hD)
        rwa [perturb_comm (closureExp hD y.toVec.1) (closureExp hD x.toVec.1),
          perturb_uniform] at h
      linarith
    norm_eq_zero_iff := fun x ↦ by
      change δ (closureExp hD x.toVec.1) (uniformComp D hD) = 0 ↔ x = 0
      rw [hA1.2.1]
      refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, toVec_zero, closureExp_zero]⟩
      ext i
      have hclr := congrArg clr h
      rw [clr_closureExp, clr_uniformComp] at hclr
      exact congrArg (fun v : sumZeroHyperplane D ↦ v.1 i) hclr }

@[instance_reducible]
private noncomputable def normedAddCommGroup {D : ℕ} (hD : 1 ≤ D)
    {δ : OpenSimplex D → OpenSimplex D → ℝ} (hA1 : IsSimplexMetric δ)
    (hA2 : IsPerturbInvariant δ) (hA3 : IsPowerHomog δ) : NormedAddCommGroup (DeltaSpace D) :=
  let _ : Norm (DeltaSpace D) := normInst hD δ
  NormedAddCommGroup.ofCore (core hD hA1 hA2 hA3)

@[instance_reducible]
private noncomputable def normedSpace {D : ℕ} (hD : 1 ≤ D)
    {δ : OpenSimplex D → OpenSimplex D → ℝ} (hA1 : IsSimplexMetric δ)
    (hA2 : IsPerturbInvariant δ) (hA3 : IsPowerHomog δ) :
    @NormedSpace ℝ (DeltaSpace D) _ (normedAddCommGroup hD hA1 hA2 hA3).toSeminormedAddCommGroup :=
  let _ : Norm (DeltaSpace D) := normInst hD δ
  let _ : NormedAddCommGroup (DeltaSpace D) := normedAddCommGroup hD hA1 hA2 hA3
  NormedSpace.ofCore (core hD hA1 hA2 hA3)

@[instance_reducible]
private noncomputable def innerProductSpace {D : ℕ} (hD : 1 ≤ D)
    {δ : OpenSimplex D → OpenSimplex D → ℝ} (hA1 : IsSimplexMetric δ)
    (hA2 : IsPerturbInvariant δ) (hA3 : IsPowerHomog δ) (hA4 : IsParallelogramLaw δ hD) :
    @InnerProductSpace ℝ (DeltaSpace D) _
      (normedAddCommGroup hD hA1 hA2 hA3).toSeminormedAddCommGroup :=
  let _ : NormedAddCommGroup (DeltaSpace D) := normedAddCommGroup hD hA1 hA2 hA3
  let _ : NormedSpace ℝ (DeltaSpace D) := normedSpace hD hA1 hA2 hA3
  InnerProductSpace.ofNorm (𝕜 := ℝ) (E := DeltaSpace D) fun x y ↦ by
    have hpar := hA4 (closureExp hD x.toVec.1) (closureExp hD y.toVec.1)
    rw [← closureExp_add hD, ← closureExp_sub hD] at hpar
    change δ (closureExp hD (x.toVec + y.toVec).1) (uniformComp D hD) *
        δ (closureExp hD (x.toVec + y.toVec).1) (uniformComp D hD) +
      δ (closureExp hD (x.toVec - y.toVec).1) (uniformComp D hD) *
        δ (closureExp hD (x.toVec - y.toVec).1) (uniformComp D hD) =
      2 * (δ (closureExp hD x.toVec.1) (uniformComp D hD) *
          δ (closureExp hD x.toVec.1) (uniformComp D hD) +
        δ (closureExp hD y.toVec.1) (uniformComp D hD) *
          δ (closureExp hD y.toVec.1) (uniformComp D hD))
    linarith

end DeltaSpace

/-! ### Continuous bilinear form, Riesz operator, and characterization -/

private noncomputable def deltaBilinLinear {D : ℕ} (hD : 1 ≤ D)
    {δ : OpenSimplex D → OpenSimplex D → ℝ} (hA1 : IsSimplexMetric δ)
    (hA2 : IsPerturbInvariant δ) (hA3 : IsPowerHomog δ) (hA4 : IsParallelogramLaw δ hD) :
    sumZeroHyperplane D →ₗ[ℝ] sumZeroHyperplane D →ₗ[ℝ] ℝ :=
  let _ : NormedAddCommGroup (DeltaSpace D) := DeltaSpace.normedAddCommGroup hD hA1 hA2 hA3
  let _ : InnerProductSpace ℝ (DeltaSpace D) := DeltaSpace.innerProductSpace hD hA1 hA2 hA3 hA4
  { toFun := fun u ↦
      { toFun := fun v ↦ ⟪(⟨u⟩ : DeltaSpace D), (⟨v⟩ : DeltaSpace D)⟫_ℝ
        map_add' := fun v w ↦ inner_add_right (⟨u⟩ : DeltaSpace D) (⟨v⟩ : DeltaSpace D) ⟨w⟩
        map_smul' := fun c v ↦ by
          change ⟪(⟨u⟩ : DeltaSpace D), c • (⟨v⟩ : DeltaSpace D)⟫_ℝ =
            c * ⟪(⟨u⟩ : DeltaSpace D), (⟨v⟩ : DeltaSpace D)⟫_ℝ
          exact real_inner_smul_right _ _ _ }
    map_add' := fun u₁ u₂ ↦ by
      ext v
      exact inner_add_left (⟨u₁⟩ : DeltaSpace D) (⟨u₂⟩ : DeltaSpace D) ⟨v⟩
    map_smul' := fun c u ↦ by
      ext v
      change ⟪c • (⟨u⟩ : DeltaSpace D), (⟨v⟩ : DeltaSpace D)⟫_ℝ =
        c * ⟪(⟨u⟩ : DeltaSpace D), (⟨v⟩ : DeltaSpace D)⟫_ℝ
      exact real_inner_smul_left _ _ _ }

private noncomputable def deltaBilinCLM {D : ℕ} (hD : 1 ≤ D)
    {δ : OpenSimplex D → OpenSimplex D → ℝ} (hA1 : IsSimplexMetric δ)
    (hA2 : IsPerturbInvariant δ) (hA3 : IsPowerHomog δ) (hA4 : IsParallelogramLaw δ hD) :
    sumZeroHyperplane D →L[ℝ] sumZeroHyperplane D →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (deltaBilinLinear hD hA1 hA2 hA3 hA4))

private lemma deltaBilinCLM_apply {D : ℕ} (hD : 1 ≤ D)
    {δ : OpenSimplex D → OpenSimplex D → ℝ} (hA1 : IsSimplexMetric δ)
    (hA2 : IsPerturbInvariant δ) (hA3 : IsPowerHomog δ) (hA4 : IsParallelogramLaw δ hD)
    (u v : sumZeroHyperplane D) :
    deltaBilinCLM hD hA1 hA2 hA3 hA4 u v =
      @inner ℝ (DeltaSpace D)
        (DeltaSpace.innerProductSpace hD hA1 hA2 hA3 hA4).toInner ⟨u⟩ ⟨v⟩ :=
  rfl

private lemma deltaBilinCLM_symm {D : ℕ} (hD : 1 ≤ D)
    {δ : OpenSimplex D → OpenSimplex D → ℝ} (hA1 : IsSimplexMetric δ)
    (hA2 : IsPerturbInvariant δ) (hA3 : IsPowerHomog δ) (hA4 : IsParallelogramLaw δ hD)
    (u v : sumZeroHyperplane D) :
    deltaBilinCLM hD hA1 hA2 hA3 hA4 u v = deltaBilinCLM hD hA1 hA2 hA3 hA4 v u := by
  let _ : NormedAddCommGroup (DeltaSpace D) := DeltaSpace.normedAddCommGroup hD hA1 hA2 hA3
  let _ : InnerProductSpace ℝ (DeltaSpace D) := DeltaSpace.innerProductSpace hD hA1 hA2 hA3 hA4
  exact real_inner_comm (⟨v⟩ : DeltaSpace D) ⟨u⟩

private lemma deltaBilinCLM_self {D : ℕ} (hD : 1 ≤ D)
    {δ : OpenSimplex D → OpenSimplex D → ℝ} (hA1 : IsSimplexMetric δ)
    (hA2 : IsPerturbInvariant δ) (hA3 : IsPowerHomog δ) (hA4 : IsParallelogramLaw δ hD)
    (u : sumZeroHyperplane D) :
    deltaBilinCLM hD hA1 hA2 hA3 hA4 u u = δ (closureExp hD u.1) (uniformComp D hD) ^ 2 := by
  let _ : NormedAddCommGroup (DeltaSpace D) := DeltaSpace.normedAddCommGroup hD hA1 hA2 hA3
  let _ : InnerProductSpace ℝ (DeltaSpace D) := DeltaSpace.innerProductSpace hD hA1 hA2 hA3 hA4
  exact real_inner_self_eq_norm_sq (⟨u⟩ : DeltaSpace D)

private lemma deltaBilinCLM_perm {D : ℕ} (hD : 1 ≤ D)
    {δ : OpenSimplex D → OpenSimplex D → ℝ} (hA1 : IsSimplexMetric δ)
    (hA2 : IsPerturbInvariant δ) (hA3 : IsPowerHomog δ) (hA4 : IsParallelogramLaw δ hD)
    (hA5 : IsPermInvariant δ) (σ : Equiv.Perm (Fin D)) (u v : sumZeroHyperplane D) :
    deltaBilinCLM hD hA1 hA2 hA3 hA4 (permHyperplane σ u) (permHyperplane σ v) =
      deltaBilinCLM hD hA1 hA2 hA3 hA4 u v := by
  let _ : NormedAddCommGroup (DeltaSpace D) := DeltaSpace.normedAddCommGroup hD hA1 hA2 hA3
  let _ : InnerProductSpace ℝ (DeltaSpace D) := DeltaSpace.innerProductSpace hD hA1 hA2 hA3 hA4
  have hnorm : ∀ w : sumZeroHyperplane D,
      ‖(⟨permHyperplane σ w⟩ : DeltaSpace D)‖ = ‖(⟨w⟩ : DeltaSpace D)‖ := fun w ↦ by
    change δ (closureExp hD (permHyperplane σ w).1) (uniformComp D hD) =
      δ (closureExp hD w.1) (uniformComp D hD)
    rw [← permuteComp_closureExp hD σ w, ← permuteComp_uniformComp hD σ,
      hA5 σ (closureExp hD w.1) (uniformComp D hD), permuteComp_uniformComp]
  have hpol_lhs := real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two
    (⟨permHyperplane σ u⟩ : DeltaSpace D) ⟨permHyperplane σ v⟩
  have hpol_rhs := real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two
    (⟨u⟩ : DeltaSpace D) ⟨v⟩
  have hadd : (⟨permHyperplane σ u⟩ : DeltaSpace D) + ⟨permHyperplane σ v⟩ =
      ⟨permHyperplane σ (u + v)⟩ := by
    ext; simp [map_add]
  have hadd_uv : (⟨u⟩ : DeltaSpace D) + ⟨v⟩ = ⟨u + v⟩ := rfl
  rw [deltaBilinCLM_apply, deltaBilinCLM_apply]
  change ⟪(⟨permHyperplane σ u⟩ : DeltaSpace D), ⟨permHyperplane σ v⟩⟫_ℝ =
    ⟪(⟨u⟩ : DeltaSpace D), ⟨v⟩⟫_ℝ
  rw [hpol_lhs, hpol_rhs, hadd, hadd_uv, hnorm (u + v), hnorm u, hnorm v]

private noncomputable def rieszOp {D : ℕ} (hD : 1 ≤ D)
    {δ : OpenSimplex D → OpenSimplex D → ℝ} (hA1 : IsSimplexMetric δ)
    (hA2 : IsPerturbInvariant δ) (hA3 : IsPowerHomog δ) (hA4 : IsParallelogramLaw δ hD) :
    sumZeroHyperplane D →L[ℝ] sumZeroHyperplane D :=
  have := FiniteDimensional.completeSpace ℝ (sumZeroHyperplane D)
  InnerProductSpace.continuousLinearMapOfBilin (deltaBilinCLM hD hA1 hA2 hA3 hA4)

private lemma inner_rieszOp {D : ℕ} (hD : 1 ≤ D)
    {δ : OpenSimplex D → OpenSimplex D → ℝ} (hA1 : IsSimplexMetric δ)
    (hA2 : IsPerturbInvariant δ) (hA3 : IsPowerHomog δ) (hA4 : IsParallelogramLaw δ hD)
    (u v : sumZeroHyperplane D) :
    ⟪rieszOp hD hA1 hA2 hA3 hA4 u, v⟫_ℝ = deltaBilinCLM hD hA1 hA2 hA3 hA4 u v := by
  have := FiniteDimensional.completeSpace ℝ (sumZeroHyperplane D)
  exact InnerProductSpace.continuousLinearMapOfBilin_apply _ u v

private lemma rieszOp_isSymmetric {D : ℕ} (hD : 1 ≤ D)
    {δ : OpenSimplex D → OpenSimplex D → ℝ} (hA1 : IsSimplexMetric δ)
    (hA2 : IsPerturbInvariant δ) (hA3 : IsPowerHomog δ) (hA4 : IsParallelogramLaw δ hD) :
    (rieszOp hD hA1 hA2 hA3 hA4).toLinearMap.IsSymmetric := by
  intro u v
  change ⟪rieszOp hD hA1 hA2 hA3 hA4 u, v⟫_ℝ = ⟪u, rieszOp hD hA1 hA2 hA3 hA4 v⟫_ℝ
  rw [inner_rieszOp, real_inner_comm (rieszOp hD hA1 hA2 hA3 hA4 v) u, inner_rieszOp,
    deltaBilinCLM_symm]

private lemma rieszOp_comm_perm {D : ℕ} (hD : 1 ≤ D)
    {δ : OpenSimplex D → OpenSimplex D → ℝ} (hA1 : IsSimplexMetric δ)
    (hA2 : IsPerturbInvariant δ) (hA3 : IsPowerHomog δ) (hA4 : IsParallelogramLaw δ hD)
    (hA5 : IsPermInvariant δ) (σ : Equiv.Perm (Fin D)) (u : sumZeroHyperplane D) :
    rieszOp hD hA1 hA2 hA3 hA4 (permHyperplane σ u) =
      permHyperplane σ (rieszOp hD hA1 hA2 hA3 hA4 u) := by
  refine ext_inner_right ℝ fun w ↦ ?_
  have hw : w = permHyperplane σ (permHyperplane σ⁻¹ w) := by
    rw [← permHyperplane_symm, LinearIsometryEquiv.apply_symm_apply]
  calc
    ⟪rieszOp hD hA1 hA2 hA3 hA4 (permHyperplane σ u), w⟫_ℝ
      = deltaBilinCLM hD hA1 hA2 hA3 hA4 (permHyperplane σ u)
          (permHyperplane σ (permHyperplane σ⁻¹ w)) := by
          conv_lhs => rhs; rw [hw]
          exact inner_rieszOp hD hA1 hA2 hA3 hA4 _ _
    _ = deltaBilinCLM hD hA1 hA2 hA3 hA4 u (permHyperplane σ⁻¹ w) :=
          deltaBilinCLM_perm hD hA1 hA2 hA3 hA4 hA5 σ u (permHyperplane σ⁻¹ w)
    _ = ⟪rieszOp hD hA1 hA2 hA3 hA4 u, permHyperplane σ⁻¹ w⟫_ℝ :=
          (inner_rieszOp hD hA1 hA2 hA3 hA4 u _).symm
    _ = ⟪permHyperplane σ (rieszOp hD hA1 hA2 hA3 hA4 u), w⟫_ℝ := by
          conv_rhs => rhs; rw [hw]
          exact ((permHyperplane σ).inner_map_map _ _).symm

/-- Existence of a pair of compositions at strictly positive Aitchison distance when `2 ≤ D`. -/
theorem exists_dA_pos {D : ℕ} (hD : 2 ≤ D) :
    ∃ p q : OpenSimplex D, 0 < dA p q := by
  let x : sumZeroHyperplane D := diffBasisVec ⟨0, by omega⟩ ⟨1, by omega⟩
  have hx0 : x ≠ 0 := by
    intro h0
    have h := congrArg (fun v : sumZeroHyperplane D ↦ v.1 ⟨0, by omega⟩) h0
    simp [x, diffBasisVec_apply] at h
  let p := closureExp (by omega) x.1
  let q := uniformComp D (by omega)
  refine ⟨p, q, dA_pos_of_ne fun hpq ↦ hx0 ?_⟩
  have hclr := congrArg clr hpq
  simpa [p, q, clr_closureExp, clr_uniformComp] using hclr

/-- **Characterization of the Aitchison distance — forward direction** (`thm:characterization`,
`main.tex:189-198`, `appendix.tex:1354-1495`): for $2 \le D$, any $\delta : \mathcal{S}^D \to
\mathcal{S}^D \to \mathbb{R}$ satisfying (A1)–(A5) equals $\kappa d_A$ for a unique constant
$\kappa > 0$. -/
theorem aitchison_characterization {D : ℕ} (hD : 2 ≤ D)
    {δ : OpenSimplex D → OpenSimplex D → ℝ}
    (hA1 : IsSimplexMetric δ) (hA2 : IsPerturbInvariant δ) (hA3 : IsPowerHomog δ)
    (hA4 : IsParallelogramLaw δ (by omega)) (hA5 : IsPermInvariant δ) :
    ∃! κ : ℝ, 0 < κ ∧ ∀ p q : OpenSimplex D, δ p q = κ * dA p q := by
  have hD1 : 1 ≤ D := by omega
  let M := rieszOp hD1 hA1 hA2 hA3 hA4
  have hMsym : M.toLinearMap.IsSymmetric := rieszOp_isSymmetric hD1 hA1 hA2 hA3 hA4
  have hfin : Module.finrank ℝ (sumZeroHyperplane D) = D - 1 := finrank_sumZeroHyperplane hD1
  let i₀ : Fin (D - 1) := ⟨0, by omega⟩
  let lam : ℝ := hMsym.eigenvalues hfin i₀
  have heig : Module.End.HasEigenvalue M.toLinearMap lam := hMsym.hasEigenvalue_eigenvalues hfin i₀
  have hE_ne : Module.End.eigenspace M.toLinearMap lam ≠ ⊥ :=
    Module.End.hasEigenvalue_iff.mp heig
  have hE_inv : ∀ σ : Equiv.Perm (Fin D),
      ∀ u ∈ Module.End.eigenspace M.toLinearMap lam,
        permHyperplane σ u ∈ Module.End.eigenspace M.toLinearMap lam := by
    intro σ u hu
    rw [Module.End.mem_eigenspace_iff] at hu ⊢
    change M (permHyperplane σ u) = lam • permHyperplane σ u
    rw [rieszOp_comm_perm hD1 hA1 hA2 hA3 hA4 hA5 σ u]
    change permHyperplane σ (M.toLinearMap u) = lam • permHyperplane σ u
    rw [hu, map_smul]
  have hE_top : Module.End.eigenspace M.toLinearMap lam = ⊤ :=
    permHyperplane_irreducible hD1 _ hE_ne hE_inv
  have hM_scalar : ∀ u : sumZeroHyperplane D, M u = lam • u := fun u ↦
    Module.End.mem_eigenspace_iff.mp (hE_top ▸ Submodule.mem_top)
  have hlam_pos : 0 < lam := by
    refine eigenvalue_pos_of_pos heig fun u hu0 ↦ ?_
    change 0 < ⟪u, M u⟫_ℝ
    rw [real_inner_comm, inner_rieszOp, deltaBilinCLM_self]
    have hne : closureExp hD1 u.1 ≠ uniformComp D hD1 := by
      intro heq
      apply hu0
      have hclr := congrArg clr heq
      simpa [clr_closureExp, clr_uniformComp] using hclr
    have hpos : 0 < δ (closureExp hD1 u.1) (uniformComp D hD1) :=
      lt_of_le_of_ne (hA1.1 _ _) (fun h0 ↦ hne ((hA1.2.1 _ _).mp h0.symm))
    positivity
  let κ : ℝ := Real.sqrt lam
  have hκ_pos : 0 < κ := Real.sqrt_pos.mpr hlam_pos
  have hδ_eq : ∀ p q : OpenSimplex D, δ p q = κ * dA p q := by
    intro p q
    have hred : δ p q = δ (closureExp hD1 (clr p - clr q).1) (uniformComp D hD1) := by
      rw [DeltaSpace.closureExp_sub hD1, closureExp_clr, closureExp_clr]
      exact delta_eq_norm_sub hD1 hA2 p q
    have hsq : δ p q ^ 2 = (κ * dA p q) ^ 2 := by
      rw [hred, ← deltaBilinCLM_self hD1 hA1 hA2 hA3 hA4 (clr p - clr q),
        ← inner_rieszOp hD1 hA1 hA2 hA3 hA4]
      change ⟪M (clr p - clr q), clr p - clr q⟫_ℝ = (κ * dA p q) ^ 2
      rw [hM_scalar, inner_smul_left, real_inner_self_eq_norm_sq, mul_pow, dA_def]
      have hκ_sq : κ ^ 2 = lam := Real.sq_sqrt hlam_pos.le
      have hnorm_sub : ‖clr p - clr q‖ = ‖(clr p).1 - (clr q).1‖ := rfl
      simp only [conj_trivial, hκ_sq, hnorm_sub]
    have hlhs : 0 ≤ δ p q := hA1.1 p q
    have hrhs : 0 ≤ κ * dA p q := mul_nonneg hκ_pos.le (dA_nonneg p q)
    nlinarith
  refine ⟨κ, ⟨hκ_pos, hδ_eq⟩, ?_⟩
  rintro κ' ⟨_, hκ'_eq⟩
  obtain ⟨p₀, q₀, hpq₀⟩ := exists_dA_pos hD
  have heq₀ : κ' * dA p₀ q₀ = κ * dA p₀ q₀ := (hκ'_eq p₀ q₀).symm.trans (hδ_eq p₀ q₀)
  exact mul_right_cancel₀ hpq₀.ne' heq₀

/-- **Converse of the Aitchison characterization** (`appendix.tex:1497-1528`): for all $1 \le D$
and $\kappa > 0$, $\kappa d_A$ satisfies axioms (A1)–(A5). -/
theorem scale_dA_satisfies_axioms {D : ℕ} (hD : 1 ≤ D) {κ : ℝ} (hκ : 0 < κ) :
    let δ := fun p q : OpenSimplex D ↦ κ * dA p q
    IsSimplexMetric δ ∧ IsPerturbInvariant δ ∧ IsPowerHomog δ ∧
      IsParallelogramLaw δ hD ∧ IsPermInvariant δ := by
  intro δ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun p q ↦ mul_nonneg hκ.le (dA_nonneg p q), fun p q ↦ ?_,
      fun p q ↦ by dsimp only [δ]; rw [dA_symm], fun p q r ↦ ?_⟩
    · dsimp only [δ]
      rw [mul_eq_zero, or_iff_right hκ.ne', dA_eq_zero_iff]
    · dsimp only [δ]
      have htri := dA_triangle p q r
      nlinarith
  · intro c p q
    dsimp only [δ]
    rw [dA_perturb_left]
  · intro α p q
    dsimp only [δ]
    rw [dA_powering]
    ring
  · intro v w
    dsimp only [δ]
    have hnorm : ∀ u : OpenSimplex D, dA u (uniformComp D hD) = ‖(clr u).1‖ := fun u ↦ by
      rw [dA_def, clr_uniformComp, Submodule.coe_zero, sub_zero]
    rw [hnorm (perturb v w), hnorm (perturb v (aitchisonInv w)), hnorm v, hnorm w,
      clr_perturb, clr_perturb, clr_aitchisonInv, Submodule.coe_add, Submodule.coe_add,
      Submodule.coe_neg, ← sub_eq_add_neg]
    have hpar := parallelogram_law_with_norm ℝ (clr v).1 (clr w).1
    linear_combination κ ^ 2 * hpar
  · intro σ p q
    dsimp only [δ]
    rw [dA_permuteComp]

/-- Equivalence form of `thm:characterization` for $2 \le D$: $\delta$ satisfies (A1)–(A5) if and
only if $\delta = \kappa d_A$ for some $\kappa > 0$. -/
theorem aitchison_characterization_iff {D : ℕ} (hD : 2 ≤ D)
    (δ : OpenSimplex D → OpenSimplex D → ℝ) :
    (IsSimplexMetric δ ∧ IsPerturbInvariant δ ∧ IsPowerHomog δ ∧
      IsParallelogramLaw δ (by omega) ∧ IsPermInvariant δ) ↔
      ∃ κ : ℝ, 0 < κ ∧ ∀ p q : OpenSimplex D, δ p q = κ * dA p q := by
  constructor
  · rintro ⟨hA1, hA2, hA3, hA4, hA5⟩
    obtain ⟨κ, hκ, _⟩ := aitchison_characterization hD hA1 hA2 hA3 hA4 hA5
    exact ⟨κ, hκ⟩
  · rintro ⟨κ, hκ, hδ⟩
    have hfun : δ = fun p q ↦ κ * dA p q := by
      ext p q; exact hδ p q
    rw [hfun]
    exact scale_dA_satisfies_axioms (by omega) hκ

/-- `OpenSimplex 1` is a subsingleton (`appendix.tex:680-681`). -/
theorem subsingleton_openSimplex_one : Subsingleton (OpenSimplex 1) :=
  ⟨fun p q ↦ by
    ext i
    have hp := p.sum_eq_one
    have hq := q.sum_eq_one
    simp only [Fin.sum_univ_one] at hp hq
    rw [Subsingleton.elim i 0, hp, hq]⟩

/-- Degenerate $D = 1$ note (`appendix.tex:680-681, 1494-1495`): on `OpenSimplex 1`, every metric
vanishes identically and therefore equals $\kappa d_A$ for *every* $\kappa > 0$ (so existence
continues to hold at $D = 1$, while uniqueness of $\kappa$ requires $2 \le D$). -/
theorem simplexMetric_eq_scale_dA_dim_one {δ : OpenSimplex 1 → OpenSimplex 1 → ℝ}
    (hA1 : IsSimplexMetric δ) (κ : ℝ) (p q : OpenSimplex 1) :
    δ p q = κ * dA p q := by
  have hpq : p = q := subsingleton_openSimplex_one.elim p q
  rw [hpq, hA1.self q, dA_self, mul_zero]

/-! ### Tightness of the axioms: the $\ell_1$-CLR metric (`rem:l1`) -/

/-- The $\ell_1$-CLR metric $d_{A,1}(p, q) = \|\mathrm{clr}_D(p) - \mathrm{clr}_D(q)\|_1$ on
`OpenSimplex D` (`rem:l1`, `appendix.tex:1815-1818`). -/
noncomputable def dAOne {D : ℕ} (p q : OpenSimplex D) : ℝ :=
  ∑ i : Fin D, |(clr p).1 i - (clr q).1 i|

/-- Unfolding formula for `dAOne`. -/
theorem dAOne_def {D : ℕ} (p q : OpenSimplex D) :
    dAOne p q = ∑ i : Fin D, |(clr p).1 i - (clr q).1 i| := by
  rw [dAOne]

/-- Self-distance under `dAOne` is zero. -/
@[simp]
theorem dAOne_self {D : ℕ} (p : OpenSimplex D) : dAOne p p = 0 := by
  simp [dAOne_def]

/-- `dAOne` is a metric on `OpenSimplex D` (axiom A1). -/
theorem dAOne_isSimplexMetric {D : ℕ} : IsSimplexMetric (dAOne (D := D)) := by
  refine ⟨fun p q ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg _, fun p q ↦ ?_, fun p q ↦ ?_,
    fun p q r ↦ ?_⟩
  · constructor
    · intro h0
      have hall : ∀ i ∈ (Finset.univ : Finset (Fin D)), |(clr p).1 i - (clr q).1 i| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg _).mp h0
      refine clr_injective ?_
      ext i
      exact sub_eq_zero.mp (abs_eq_zero.mp (hall i (Finset.mem_univ i)))
    · rintro rfl
      exact dAOne_self p
  · simp_rw [dAOne_def, abs_sub_comm]
  · simp_rw [dAOne_def]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ abs_sub_le ((clr p).1 i) ((clr q).1 i) ((clr r).1 i)

/-- `dAOne` is perturbation-invariant (axiom A2). -/
@[simp]
theorem dAOne_perturb_left {D : ℕ} (c p q : OpenSimplex D) :
    dAOne (perturb c p) (perturb c q) = dAOne p q := by
  simp [dAOne_def]

/-- `dAOne` is powering-homogeneous (axiom A3). -/
@[simp]
theorem dAOne_powering {D : ℕ} (α : ℝ) (p q : OpenSimplex D) :
    dAOne (powering α p) (powering α q) = |α| * dAOne p q := by
  rw [dAOne_def, dAOne_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [clr_powering, clr_powering, Submodule.coe_smul, Submodule.coe_smul, PiLp.smul_apply,
    PiLp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul]

/-- `dAOne` is permutation-invariant (axiom A5). -/
@[simp]
theorem dAOne_permuteComp {D : ℕ} (σ : Equiv.Perm (Fin D)) (p q : OpenSimplex D) :
    dAOne (permuteComp σ p) (permuteComp σ q) = dAOne p q := by
  rw [dAOne_def, dAOne_def]
  simp_rw [clr_permuteComp_apply]
  exact Equiv.sum_comp σ⁻¹ (fun i ↦ |(clr p).1 i - (clr q).1 i|)

/-- `dAOne` satisfies axioms (A1), (A2), (A3), and (A5) in every dimension `D` (`rem:l1`). -/
theorem dAOne_satisfies_A1_A2_A3_A5 {D : ℕ} :
    IsSimplexMetric (dAOne (D := D)) ∧
      IsPerturbInvariant (dAOne (D := D)) ∧
      IsPowerHomog (dAOne (D := D)) ∧
      IsPermInvariant (dAOne (D := D)) :=
  ⟨dAOne_isSimplexMetric, dAOne_perturb_left, dAOne_powering, dAOne_permuteComp⟩

private lemma sum_abs_diffBasisVec_three {D : ℕ} (hD : 3 ≤ D) :
    let i0 : Fin D := ⟨0, by omega⟩
    let i1 : Fin D := ⟨1, by omega⟩
    let i2 : Fin D := ⟨2, by omega⟩
    let u : sumZeroHyperplane D := diffBasisVec i0 i1
    let v : sumZeroHyperplane D := diffBasisVec i0 i2
    (∑ k : Fin D, |u.1 k| = 2) ∧
    (∑ k : Fin D, |v.1 k| = 2) ∧
    (∑ k : Fin D, |(u + v).1 k| = 4) ∧
    (∑ k : Fin D, |(u - v).1 k| = 2) := by
  intro i0 i1 i2 u v
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  let S : Finset (Fin D) := {i0, i1, i2}
  have hmem01 : i0 ∉ ({i1, i2} : Finset (Fin D)) := by simp [h01, h02]
  have hmem12 : i1 ∉ ({i2} : Finset (Fin D)) := by simp [h12]
  have hsum_split : ∀ f : Fin D → ℝ, (∀ k : Fin D, k ∉ S → f k = 0) →
      ∑ k : Fin D, f k = f i0 + f i1 + f i2 := by
    intro f hf
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun k _ hk ↦ hf k hk)]
    simp only [S, Finset.sum_insert hmem01, Finset.sum_insert hmem12, Finset.sum_singleton]
    ring
  have hu_out : ∀ k : Fin D, k ∉ S → |u.1 k| = 0 := by
    intro k hk
    have hk0 : k ≠ i0 := fun h ↦ hk (by simp [S, h])
    have hk1 : k ≠ i1 := fun h ↦ hk (by simp [S, h])
    simp [u, diffBasisVec_apply, hk0, hk1]
  have hv_out : ∀ k : Fin D, k ∉ S → |v.1 k| = 0 := by
    intro k hk
    have hk0 : k ≠ i0 := fun h ↦ hk (by simp [S, h])
    have hk2 : k ≠ i2 := fun h ↦ hk (by simp [S, h])
    simp [v, diffBasisVec_apply, hk0, hk2]
  have huv_add_out : ∀ k : Fin D, k ∉ S → |(u + v).1 k| = 0 := by
    intro k hk
    have hk0 : k ≠ i0 := fun h ↦ hk (by simp [S, h])
    have hk1 : k ≠ i1 := fun h ↦ hk (by simp [S, h])
    have hk2 : k ≠ i2 := fun h ↦ hk (by simp [S, h])
    simp [u, v, diffBasisVec_apply, hk0, hk1, hk2]
  have huv_sub_out : ∀ k : Fin D, k ∉ S → |(u - v).1 k| = 0 := by
    intro k hk
    have hk0 : k ≠ i0 := fun h ↦ hk (by simp [S, h])
    have hk1 : k ≠ i1 := fun h ↦ hk (by simp [S, h])
    have hk2 : k ≠ i2 := fun h ↦ hk (by simp [S, h])
    simp [u, v, diffBasisVec_apply, hk0, hk1, hk2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsum_split _ hu_out]
    simp only [u, diffBasisVec_apply, h01, h01.symm, h02.symm, h12.symm, ↓reduceIte]
    norm_num
  · rw [hsum_split _ hv_out]
    simp only [v, diffBasisVec_apply, h02, h02.symm, h01.symm, h12, ↓reduceIte]
    norm_num
  · rw [hsum_split _ huv_add_out]
    simp only [u, v, Submodule.coe_add, PiLp.add_apply, diffBasisVec_apply,
      h01, h01.symm, h02, h02.symm, h12, h12.symm, ↓reduceIte]
    norm_num
  · rw [hsum_split _ huv_sub_out]
    simp only [u, v, Submodule.coe_sub, PiLp.sub_apply, diffBasisVec_apply,
      h01, h01.symm, h02, h02.symm, h12, h12.symm, ↓reduceIte]
    norm_num

/-- `dAOne` fails the parallelogram law (A4) for all $3 \le D$, witnessed by
$u = (1, -1, 0, \dots)$ and $v = (1, 0, -1, 0, \dots)$ in $\mathcal{H}_D$ where
$N_1(u) = N_1(v) = 2$, $N_1(u + v) = 4$, $N_1(u - v) = 2$, and $16 + 4 \ne 8 + 8$
(`rem:l1`, `appendix.tex:1817`). -/
theorem dAOne_not_isParallelogramLaw {D : ℕ} (hD : 3 ≤ D) :
    ¬ IsParallelogramLaw (dAOne (D := D)) (by omega) := by
  have hD1 : 1 ≤ D := by omega
  obtain ⟨hu, hv, huv_add, huv_sub⟩ := sum_abs_diffBasisVec_three hD
  set u : sumZeroHyperplane D := diffBasisVec ⟨0, by omega⟩ ⟨1, by omega⟩
  set v : sumZeroHyperplane D := diffBasisVec ⟨0, by omega⟩ ⟨2, by omega⟩
  intro hA4
  have hinst := hA4 (closureExp hD1 u.1) (closureExp hD1 v.1)
  have hnorm : ∀ w : sumZeroHyperplane D,
      dAOne (closureExp hD1 w.1) (uniformComp D hD1) = ∑ k : Fin D, |w.1 k| := fun w ↦ by
    rw [dAOne_def, clr_closureExp, clr_uniformComp, Submodule.coe_zero]
    simp
  rw [← DeltaSpace.closureExp_add hD1, ← DeltaSpace.closureExp_sub hD1,
    hnorm (u + v), hnorm (u - v), hnorm u, hnorm v, huv_add, huv_sub, hu, hv] at hinst
  norm_num at hinst

/-- **Tightness of the axioms** (`rem:l1`, `appendix.tex:1815-1818`): for every $3 \le D$, `dAOne`
satisfies (A1)–(A3) and (A5) yet violates the parallelogram axiom (A4). -/
theorem l1_clr_tightness {D : ℕ} (hD : 3 ≤ D) :
    IsSimplexMetric (dAOne (D := D)) ∧
      IsPerturbInvariant (dAOne (D := D)) ∧
      IsPowerHomog (dAOne (D := D)) ∧
      IsPermInvariant (dAOne (D := D)) ∧
      ¬ IsParallelogramLaw (dAOne (D := D)) (by omega) :=
  ⟨dAOne_isSimplexMetric, dAOne_perturb_left, dAOne_powering, dAOne_permuteComp,
    dAOne_not_isParallelogramLaw hD⟩

end Papers.arxiv_2608_14712

end
