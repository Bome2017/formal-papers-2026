module

public import Papers.arxiv_2611_11550.Defs
public import Papers.arxiv_2611_11550.Constants
public import Papers.arxiv_2611_11550.FaithfulPairings
public import Papers.arxiv_2611_11550.ExactRankLower
public import Papers.arxiv_2611_11550.LowerBound
public import Papers.arxiv_2611_11550.PolygonComparison
public import PaperLib.LinearAlgebra.Matrix.CommutingAlgebraBounds

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Main Commuting Matrix Algebra Bounds and Corollaries

This file formalizes the main theorems and corollaries of `arXiv:2611.11550v1` (*Linear bound for
commuting matrix algebra II* by Caihua Luo, Xu Song, and Yilin Zeng, CC0 1.0):

* `regPairingRank_gt_div_gammaBoundConst`: the homogeneous regularized rank bound
  `dim_F R / C_m < \widetilde{g}_F(R)` for `m ≥ 2` (`eq:homogeneous`).
* `regPairingRank_affine_lower_bound`: the affine regularized rank bound
  `1 + (dim_F R - 1) / C_m < \widetilde{g}_F(R)` for `m ≥ 3` and `dim_F R > 1` (`thm:rank`,
  `eq:affineregg`).
* `finrank_lt_gammaBoundConst_of_faithful_of_infinite`, `finrank_lt_gammaBoundConst_of_faithful`,
  `commuting_matrices_finrank_lt`, `commuting_matrices_finrank_le_ceil`,
  `commuting_matrices_finrank_le_three`, and `commuting_matrices_finrank_le_five`:
  the main linear dimension bounds over arbitrary fields (`thm:main`, `eq:mainstrict`,
  `eq:mainceil`, and the specializations `m = 3, 5`).
* `regPairingRank_triple_lower_bound` and `regPairingRank_triple_gt_half_add_one`:
  the quantitative 3-generator bound (`cor:quanttriple`, `eq:triplecorrection`).
* `commutingGeneratorConst_le_gammaBoundConst`, `binomLowerBound_le_commutingGeneratorConst`,
  `commutingAlgebraLowerBoundHyp`, and `commutingGeneratorConst_two_sided`:
  the generator constant upper, lower, and two-sided growth bounds (`cor:growth`, `eq:twosided`).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_11550

open MeasureTheory
open scoped TensorProduct

/-! ### Normalized Polygon Link and Homogeneous Regularized Rank Bound (`eq:homogeneous`) -/

section HomogeneousBound

private theorem cumNat_finrank_blockQuot {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {s : ℕ} (flag : Fin (s + 1) → Submodule F V) (hmono : Monotone flag)
    (h0 : flag 0 = ⊥) :
    ∀ k : ℕ, (hk : k ≤ s) →
      cumNat (fun i : Fin s ↦ Module.finrank F (blockQuot flag i)) k =
        Module.finrank F (flag ⟨k, Nat.lt_succ_of_le hk⟩) := by
  intro k
  induction k with
  | zero =>
      intro hk
      rw [cumNat_zero, show (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (s + 1)) = 0 from rfl, h0,
        finrank_bot]
  | succ k ih =>
      intro hk
      have hk_lt : k < s := Nat.lt_of_succ_le hk
      rw [cumNat_succ _ hk_lt, ih hk_lt.le]
      have hq : Module.finrank F (blockQuot flag ⟨k, hk_lt⟩) +
          Module.finrank F (flag ⟨k, Nat.lt_succ_of_le hk_lt.le⟩) =
          Module.finrank F (flag ⟨k + 1, Nat.lt_succ_of_le hk⟩) :=
        finrank_blockQuot flag hmono ⟨k, hk_lt⟩
      omega

private theorem canonicalPolygon_properties {F R : Type*} [Field F] [Infinite F]
    [CommRing R] [Algebra F R] [Nontrivial R] [FiniteDimensional F R] {m : ℕ} (hm : 2 ≤ m)
    (hgen : ∃ gen : Fin m → R, Algebra.adjoin F (Set.range gen) = ⊤) :
    let hR_pos : 0 < Module.finrank F R := Module.finrank_pos
    let hR_dual_pos : 0 < Module.finrank F (Module.Dual F R) := by
      rw [Subspace.dual_finrank_eq]; exact hR_pos
    let Fl := canonicalSlopeFiltration (pairingSpace F R) (pairingSpace_hasFullSupport F R)
      hR_pos hR_dual_pos
    let G := piecewiseLinearPolygon Fl.blockCodDim Fl.blockDomDim
    let D : ℝ := (Module.finrank F R : ℝ)
    ConvexOn ℝ (Set.Icc 0 1) G ∧ MonotoneOn G (Set.Icc 0 1) ∧
      AbsolutelyContinuousOnInterval G 0 1 ∧ G 0 = 0 ∧ G 1 = 1 ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, polygonKernel m u ≤ G u) ∧
      (∀ᵐ u ∂volume.restrict (Set.Ioo (0 : ℝ) 1), D⁻¹ ≤ deriv G u ∧ deriv G u ≤ D) ∧
      D * ∫ u in (0 : ℝ)..1, Real.sqrt (deriv G u) = regPairingRank F R := by
  intro hR_pos hR_dual_pos Fl G D
  have hs_pos : 0 < Fl.len := Fl.len_pos hR_pos
  have hsum_dom : ∑ i : Fin Fl.len, Fl.blockDomDim i = Module.finrank F R := Fl.sum_blockDomDim
  have hsum_cod : ∑ i : Fin Fl.len, Fl.blockCodDim i = Module.finrank F R := by
    simpa [Subspace.dual_finrank_eq] using Fl.sum_blockCodDim
  have hsum_eq : ∑ i : Fin Fl.len, Fl.blockCodDim i = ∑ i : Fin Fl.len, Fl.blockDomDim i :=
    hsum_cod.trans hsum_dom.symm
  have hmono : Monotone (fun i : Fin Fl.len ↦ (Fl.blockCodDim i : ℝ) / (Fl.blockDomDim i : ℝ)) :=
    Fl.slopes_strictMono.monotone
  have hG0 : G 0 = 0 :=
    piecewiseLinearPolygon_zero hs_pos Fl.blockCodDim Fl.blockDomDim Fl.blockDomDim_pos hmono
  have hG1 : G 1 = 1 :=
    piecewiseLinearPolygon_one hs_pos Fl.blockCodDim Fl.blockDomDim Fl.blockDomDim_pos hmono
      hsum_eq
  have hvert : ∀ k : ℕ, k ≤ Fl.len →
      polygonKernel m (((cumNat Fl.blockDomDim k : ℕ) : ℝ) /
          ((∑ i, Fl.blockDomDim i : ℕ) : ℝ)) ≤
        ((cumNat Fl.blockCodDim k : ℕ) : ℝ) / ((∑ i, Fl.blockDomDim i : ℕ) : ℝ) := by
    intro k hk
    rw [hsum_dom,
      cumNat_finrank_blockQuot Fl.domFlag Fl.domFlag_strictMono.monotone Fl.domFlag_zero k hk,
      cumNat_finrank_blockQuot Fl.codFlag Fl.codFlag_strictMono.monotone Fl.codFlag_zero k hk,
      Fl.codFlag_eq]
    refine polygonKernel_vertex_le_of_colength_ineq (by omega) hR_pos
      (Submodule.finrank_le _) ?_
    exact finrank_rpow_le_sub_add_matSpaceImage (by omega) hgen
      (Fl.domFlag ⟨k, Nat.lt_succ_of_le hk⟩)
  have hFG : ∀ u ∈ Set.Icc (0 : ℝ) 1, polygonKernel m u ≤ G u :=
    polygonKernel_le_piecewiseLinearPolygon hs_pos hm Fl.blockCodDim Fl.blockDomDim
      Fl.blockDomDim_pos hmono hvert
  have hbounds : ∀ᵐ u ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      D⁻¹ ≤ deriv G u ∧ deriv G u ≤ D := by
    simpa [D, hsum_dom] using ae_deriv_piecewiseLinearPolygon_bounds hs_pos Fl.blockCodDim
      Fl.blockDomDim Fl.blockCodDim_pos Fl.blockDomDim_pos hmono hsum_eq
  have hint_eq : D * ∫ u in (0 : ℝ)..1, Real.sqrt (deriv G u) = regPairingRank F R := by
    have h1 := integral_sqrt_deriv_piecewiseLinearPolygon hs_pos Fl.blockCodDim Fl.blockDomDim
      Fl.blockDomDim_pos hmono
    rw [hsum_dom] at h1
    have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hR_pos
    have h2 : D * ∫ u in (0 : ℝ)..1, Real.sqrt (deriv G u) =
        ∑ i : Fin Fl.len, Real.sqrt ((Fl.blockCodDim i : ℝ) * (Fl.blockDomDim i : ℝ)) := by
      rw [← h1, ← mul_assoc, mul_one_div_cancel hDpos.ne', one_mul]
    exact h2.trans (regPairingRank_eq_sum_sqrt (F := F) (R := R)).symm
  exact ⟨convexOn_piecewiseLinearPolygon _ _, monotoneOn_piecewiseLinearPolygon _ _,
    absolutelyContinuousOnInterval_piecewiseLinearPolygon _ _, hG0, hG1, hFG, hbounds, hint_eq⟩

/-- **Homogeneous regularized rank bound (`eq:homogeneous`)**:
over an infinite field $\mathbb{F}$, any nonzero finite-dimensional commutative unital
$\mathbb{F}$-algebra $R$ generated by at most $m \ge 2$ elements satisfies
$\dim_{\mathbb{F}} R / C_m < \widetilde{g}_{\mathbb{F}}(R)$. -/
theorem regPairingRank_gt_div_gammaBoundConst {F R : Type*} [Field F] [Infinite F]
    [CommRing R] [Algebra F R] [Nontrivial R] [FiniteDimensional F R] {m : ℕ}
    (hm : 2 ≤ m) (hgen : ∃ gen : Fin m → R, Algebra.adjoin F (Set.range gen) = ⊤) :
    (Module.finrank F R : ℝ) / gammaBoundConst m < regPairingRank F R := by
  have hR_pos : 0 < Module.finrank F R := Module.finrank_pos
  have hD_pos : (0 : ℝ) < Module.finrank F R := Nat.cast_pos.mpr hR_pos
  obtain ⟨hGc, hGm, hGA, hG0, _, hFG, hbounds, hint_eq⟩ :=
    canonicalPolygon_properties hm hgen
  have hlt := integral_sqrt_deriv_lt_of_ae_deriv_pos (convexOn_polygonKernel hm)
    (monotoneOn_polygonKernel hm) (absolutelyContinuousOnInterval_polygonKernel hm)
    (polygonKernel_zero (by omega)) hGc hGm hGA hG0 hFG (inv_pos.mpr hD_pos)
    (hbounds.mono fun _ h ↦ h.1) (continuousWithinAt_deriv_polygonKernel_zero hm)
    (deriv_polygonKernel_zero hm)
  rw [integral_sqrt_deriv_polygonKernel hm] at hlt
  have hmul := mul_lt_mul_of_pos_left hlt hD_pos
  rw [hint_eq, mul_one_div] at hmul
  exact hmul

end HomogeneousBound

/-! ### Affine Regularized Rank Bound (`thm:rank`, `eq:affineregg`) -/

section AffineRankBound

/-- **Affine regularized rank bound (`thm:rank`, `eq:affineregg`)**:
over an infinite field $\mathbb{F}$, if $R$ is a finite-dimensional commutative unital
$\mathbb{F}$-algebra generated by at most $m \ge 3$ elements with $D = \dim_{\mathbb{F}} R > 1$,
then $1 + (D - 1) / C_m < \widetilde{g}_{\mathbb{F}}(R)$. -/
theorem regPairingRank_affine_lower_bound {F R : Type*} [Field F] [Infinite F]
    [CommRing R] [Algebra F R] [Nontrivial R] [FiniteDimensional F R] {m : ℕ}
    (hm : 3 ≤ m) (hD : 1 < Module.finrank F R)
    (hgen : ∃ gen : Fin m → R, Algebra.adjoin F (Set.range gen) = ⊤) :
    1 + ((Module.finrank F R : ℝ) - 1) / gammaBoundConst m < regPairingRank F R := by
  have hD_real : (1 : ℝ) < Module.finrank F R := by exact_mod_cast hD
  obtain ⟨hGc, hGm, hGA, hG0, hG1, hFG, hbounds, hint_eq⟩ :=
    canonicalPolygon_properties (by omega : 2 ≤ m) hgen
  have hlt := endpoint_affine_lower_bound hm hD_real hGc hGm hGA hG0 hG1 hFG hbounds
  rw [hint_eq, mul_one_div] at hlt
  exact hlt

end AffineRankBound

/-! ### Main Faithful-Module and Commuting-Matrix Bounds (`thm:main`) -/

section MainTheorem

/-- Faithful-module dimension bound over an infinite field (`thm:main`, infinite-field core). -/
theorem finrank_lt_gammaBoundConst_of_faithful_of_infinite {F R V : Type*} [Field F]
    [Infinite F] [CommRing R] [Algebra F R] [FiniteDimensional F R]
    [AddCommGroup V] [Module F V] [Module R V] [IsScalarTower F R V]
    [FiniteDimensional F V] {m : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ Module.finrank F V)
    (hgen : ∃ gen : Fin m → R, Algebra.adjoin F (Set.range gen) = ⊤)
    (hfaith : IsFaithfulAction F R V) :
    (Module.finrank F R : ℝ) < gammaBoundConst m * ((Module.finrank F V : ℝ) - 1) + 1 := by
  have hCm_pos : 0 < gammaBoundConst m := gammaBoundConst_pos (by omega)
  have hn_real : (2 : ℝ) ≤ Module.finrank F V := by exact_mod_cast hn
  by_cases hR : Nontrivial R
  · by_cases hD : 1 < Module.finrank F R
    · have hlow := regPairingRank_affine_lower_bound hm hD hgen
      have hup := regPairingRank_le_finrank_of_faithful hfaith
      have hdiv : ((Module.finrank F R : ℝ) - 1) / gammaBoundConst m <
          (Module.finrank F V : ℝ) - 1 := by linarith
      have hmul := (div_lt_iff₀ hCm_pos).mp hdiv
      linarith
    · have hD_pos : 0 < Module.finrank F R := Module.finrank_pos
      have hD_eq : Module.finrank F R = 1 := by omega
      rw [hD_eq, Nat.cast_one]
      nlinarith
  · rw [not_nontrivial_iff_subsingleton] at hR
    have hD_eq : Module.finrank F R = 0 := Module.finrank_zero_of_subsingleton
    rw [hD_eq, Nat.cast_zero]
    nlinarith

private theorem infinite_ratFunc (F : Type*) [Field F] : Infinite (RatFunc F) := by
  refine Infinite.of_injective
    (fun n : ℕ ↦ algebraMap (Polynomial F) (RatFunc F) (Polynomial.X ^ n)) fun m n h ↦ ?_
  have hpoly : (Polynomial.X : Polynomial F) ^ m = Polynomial.X ^ n :=
    IsFractionRing.injective (Polynomial F) (RatFunc F) h
  have hdeg := congr_arg Polynomial.natDegree hpoly
  simpa [Polynomial.natDegree_X_pow] using hdeg

/-- Faithful-module dimension bound over an arbitrary field (`thm:main`, general module form),
proved by scalar extension to $K = \mathbb{F}(t)$. -/
theorem finrank_lt_gammaBoundConst_of_faithful {F R V : Type*} [Field F]
    [CommRing R] [Algebra F R] [FiniteDimensional F R]
    [AddCommGroup V] [Module F V] [Module R V] [IsScalarTower F R V]
    [FiniteDimensional F V] {m : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ Module.finrank F V)
    (hgen : ∃ gen : Fin m → R, Algebra.adjoin F (Set.range gen) = ⊤)
    (hfaith : IsFaithfulAction F R V) :
    (Module.finrank F R : ℝ) < gammaBoundConst m * ((Module.finrank F V : ℝ) - 1) + 1 := by
  let K := RatFunc F
  have : Infinite K := infinite_ratFunc F
  have hKK : IsFaithfulAction F K K := by
    rw [isFaithfulAction_iff]
    intro k hk
    simpa using hk 1
  let _ : Module (K ⊗[F] R) (K ⊗[F] V) := tensorProductModule F K R K V
  let _ : IsScalarTower F (K ⊗[F] R) (K ⊗[F] V) := tensorProductIsScalarTower F K R K V
  have htowerK : IsScalarTower K (K ⊗[F] R) (K ⊗[F] V) := by
    have hact : ∀ (c : K) (a : K ⊗[F] R) (z : K ⊗[F] V),
        ((c ⊗ₜ[F] (1 : R)) * a) • z = c • (a • z) := by
      intro c a z
      induction a with
      | add x y hx hy => rw [mul_add, add_smul, add_smul, smul_add, hx, hy]
      | tmul k r =>
          induction z with
          | add u v hu hv => rw [smul_add, smul_add, smul_add, hu, hv]
          | tmul k' v =>
              rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, tensorProductModule_tmul,
                tensorProductModule_tmul, smul_eq_mul, smul_eq_mul, mul_assoc,
                TensorProduct.smul_tmul', smul_eq_mul]
    refine ⟨fun c a z ↦ ?_⟩
    rw [Algebra.smul_def]
    exact hact c a z
  have hKR_faithF : IsFaithfulAction F (K ⊗[F] R) (K ⊗[F] V) :=
    isFaithfulAction_tensorProduct hKK hfaith
  have hKR_faithK : IsFaithfulAction K (K ⊗[F] R) (K ⊗[F] V) := by
    rw [isFaithfulAction_iff]
    exact isFaithfulAction_iff.mp hKR_faithF
  let bR := Module.Free.chooseBasis F R
  let bV := Module.Free.chooseBasis F V
  have : FiniteDimensional K (K ⊗[F] R) := Module.Finite.of_basis (bR.baseChange K)
  have : FiniteDimensional K (K ⊗[F] V) := Module.Finite.of_basis (bV.baseChange K)
  have hfin_KR : Module.finrank K (K ⊗[F] R) = Module.finrank F R := by
    rw [Module.finrank_eq_card_basis (bR.baseChange K), Module.finrank_eq_card_basis bR]
  have hfin_KV : Module.finrank K (K ⊗[F] V) = Module.finrank F V := by
    rw [Module.finrank_eq_card_basis (bV.baseChange K), Module.finrank_eq_card_basis bV]
  obtain ⟨gen, hgen⟩ := hgen
  let genK : Fin m → K ⊗[F] R := fun i ↦ (1 : K) ⊗ₜ[F] gen i
  have hgenK : Algebra.adjoin K (Set.range genK) = ⊤ := by
    rw [eq_top_iff]
    intro x hx
    clear hx
    induction x with
    | add a b ha hb => exact Subalgebra.add_mem _ ha hb
    | tmul k r =>
        have h1r : (1 : K) ⊗ₜ[F] r ∈ Algebra.adjoin K (Set.range genK) := by
          have hr : r ∈ Algebra.adjoin F (Set.range gen) := by rw [hgen]; trivial
          refine Algebra.adjoin_induction
            (fun y hy ↦ by
              obtain ⟨i, rfl⟩ := hy
              exact Algebra.subset_adjoin ⟨i, rfl⟩)
            (fun c ↦ by
              rw [Algebra.algebraMap_eq_smul_one (A := R) c, TensorProduct.tmul_smul,
                ← Algebra.TensorProduct.one_def, ← algebraMap_smul K c (1 : K ⊗[F] R)]
              exact Subalgebra.smul_mem _ (Subalgebra.one_mem _) _)
            (fun a b _ _ ha hb ↦ by
              rw [TensorProduct.tmul_add]
              exact Subalgebra.add_mem _ ha hb)
            (fun a b _ _ ha hb ↦ by
              have hmul := Subalgebra.mul_mem (Algebra.adjoin K (Set.range genK)) ha hb
              rwa [Algebra.TensorProduct.tmul_mul_tmul, one_mul] at hmul)
            hr
        rw [← mul_one k, ← smul_eq_mul, ← TensorProduct.smul_tmul']
        exact Subalgebra.smul_mem _ h1r k
  have hbound := finrank_lt_gammaBoundConst_of_faithful_of_infinite hm (hfin_KV ▸ hn)
    ⟨genK, hgenK⟩ hKR_faithK
  rwa [hfin_KR, hfin_KV] at hbound

/-- **Main linear bound for commuting matrix algebras (`thm:main`, `eq:mainstrict`)**:
for any field $\mathbb{F}$, $m \ge 3$, $n \ge 2$, and pairwise commuting matrices
$A_1, \dots, A_m \in M_n(\mathbb{F})$,
$\dim_{\mathbb{F}} \mathbb{F}[A_1, \dots, A_m] < C_m(n - 1) + 1$. -/
theorem commuting_matrices_finrank_lt {F : Type*} [Field F] {m n : ℕ}
    (hm : 3 ≤ m) (hn : 2 ≤ n) (A : Fin m → Matrix (Fin n) (Fin n) F)
    (hcomm : ∀ i j, A i * A j = A j * A i) :
    (Module.finrank F (Algebra.adjoin F (Set.range A)) : ℝ) <
      gammaBoundConst m * ((n : ℝ) - 1) + 1 := by
  let S := Algebra.adjoin F (Set.range A)
  have hmul_comm : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x := by
    have hgen_comm : ∀ g ∈ Set.range A, ∀ y ∈ S, g * y = y * g := by
      rintro g ⟨i, rfl⟩ y hy
      refine Algebra.adjoin_induction
        (fun z hz ↦ by obtain ⟨j, rfl⟩ := hz; exact hcomm i j)
        (fun c ↦ (Algebra.commutes c (A i)).symm)
        (fun a b _ _ ha hb ↦ by rw [mul_add, add_mul, ha, hb])
        (fun a b _ _ ha hb ↦ by rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc])
        hy
    intro x hx
    refine Algebra.adjoin_induction
      (fun g hg y hy ↦ hgen_comm g hg y hy)
      (fun c y _ ↦ Algebra.commutes c y)
      (fun a b _ _ ha hb y hy ↦ by rw [add_mul, mul_add, ha y hy, hb y hy])
      (fun a b _ _ ha hb y hy ↦ by rw [mul_assoc, hb y hy, ← mul_assoc, ha y hy, mul_assoc])
      hx
  let _ : CommRing S :=
    { (inferInstance : Ring S) with
      mul_comm := fun x y ↦ Subtype.ext (hmul_comm x.1 x.2 y.1 y.2) }
  let _ : Module S (Fin n → F) :=
    { smul := fun r v ↦ Matrix.mulVec r.1 v
      one_smul := fun v ↦ Matrix.one_mulVec v
      mul_smul := fun r₁ r₂ v ↦ by
        change Matrix.mulVec (r₁.1 * r₂.1) v = Matrix.mulVec r₁.1 (Matrix.mulVec r₂.1 v)
        rw [Matrix.mulVec_mulVec]
      smul_zero := fun r ↦ Matrix.mulVec_zero r.1
      smul_add := fun r u v ↦ Matrix.mulVec_add r.1 u v
      add_smul := fun r₁ r₂ v ↦ Matrix.add_mulVec r₁.1 r₂.1 v
      zero_smul := fun v ↦ Matrix.zero_mulVec v }
  let _ : IsScalarTower F S (Fin n → F) :=
    ⟨fun c r v ↦ by
      change Matrix.mulVec (c • r.1) v = c • (Matrix.mulVec r.1 v)
      rw [Matrix.smul_mulVec]⟩
  let gen : Fin m → S := fun i ↦ ⟨A i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hgen : Algebra.adjoin F (Set.range gen) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hmem : (x : Matrix (Fin n) (Fin n) F) ∈ S := x.2
    have himg : x.1 ∈ (Algebra.adjoin F (Set.range gen)).map S.val := by
      have hsub : Set.range A ⊆ (Algebra.adjoin F (Set.range gen)).map S.val := by
        rintro _ ⟨i, rfl⟩
        exact ⟨gen i, Algebra.subset_adjoin ⟨i, rfl⟩, rfl⟩
      exact (Algebra.adjoin_le hsub) hmem
    obtain ⟨y, hy, hyx⟩ := himg
    exact Subtype.ext hyx ▸ hy
  have hfaith : IsFaithfulAction F S (Fin n → F) := by
    rw [isFaithfulAction_iff]
    intro r hr
    apply Subtype.ext
    ext i j
    have hj := congr_fun (hr (Pi.single j 1)) i
    change Matrix.mulVec r.1 (Pi.single j 1) i = 0 at hj
    simpa [Matrix.mulVec_single] using hj
  have hn_dim : Module.finrank F (Fin n → F) = n := Module.finrank_fin_fun F
  have hn_ge2 : 2 ≤ Module.finrank F (Fin n → F) := by omega
  have hbound := finrank_lt_gammaBoundConst_of_faithful hm hn_ge2 ⟨gen, hgen⟩ hfaith
  rwa [hn_dim] at hbound

/-- **Integer ceiling bound for commuting matrix algebras (`thm:main`, `eq:mainceil`)**:
for any field $\mathbb{F}$, $m \ge 3$, $n \ge 2$, and pairwise commuting matrices
$A_1, \dots, A_m \in M_n(\mathbb{F})$,
$\dim_{\mathbb{F}} \mathbb{F}[A_1, \dots, A_m] \le \lceil C_m(n - 1) \rceil$. -/
theorem commuting_matrices_finrank_le_ceil {F : Type*} [Field F] {m n : ℕ}
    (hm : 3 ≤ m) (hn : 2 ≤ n) (A : Fin m → Matrix (Fin n) (Fin n) F)
    (hcomm : ∀ i j, A i * A j = A j * A i) :
    (Module.finrank F (Algebra.adjoin F (Set.range A)) : ℤ) ≤
      Int.ceil (gammaBoundConst m * ((n : ℝ) - 1)) := by
  have hlt := commuting_matrices_finrank_lt hm hn A hcomm
  by_contra hnot
  push Not at hnot
  have h1 : (Int.ceil (gammaBoundConst m * ((n : ℝ) - 1)) : ℝ) + 1 ≤
      (Module.finrank F (Algebra.adjoin F (Set.range A)) : ℝ) := by
    exact_mod_cast (by omega : Int.ceil (gammaBoundConst m * ((n : ℝ) - 1)) + 1 ≤
      (Module.finrank F (Algebra.adjoin F (Set.range A)) : ℤ))
  have hceil := Int.le_ceil (gammaBoundConst m * ((n : ℝ) - 1))
  linarith

/-- **Three-generator commuting matrix algebra bound (`thm:main`)**:
$\dim_{\mathbb{F}} \mathbb{F}[A, B, C] \le 2n - 2$ for $n \ge 2$. -/
theorem commuting_matrices_finrank_le_three {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n)
    (A : Fin 3 → Matrix (Fin n) (Fin n) F) (hcomm : ∀ i j, A i * A j = A j * A i) :
    Module.finrank F (Algebra.adjoin F (Set.range A)) ≤ 2 * n - 2 := by
  have hceil := commuting_matrices_finrank_le_ceil (by omega : 3 ≤ 3) hn A hcomm
  rw [gammaBoundConst_three] at hceil
  have harg : (2 : ℝ) * ((n : ℝ) - 1) = ((2 * (n : ℤ) - 2 : ℤ) : ℝ) := by
    push_cast
    ring
  rw [harg, Int.ceil_intCast] at hceil
  omega

/-- **Five-generator commuting matrix algebra bound (`thm:main`)**:
$\dim_{\mathbb{F}} \mathbb{F}[A_1, \dots, A_5] \le 6n - 6$ for $n \ge 2$. -/
theorem commuting_matrices_finrank_le_five {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n)
    (A : Fin 5 → Matrix (Fin n) (Fin n) F) (hcomm : ∀ i j, A i * A j = A j * A i) :
    Module.finrank F (Algebra.adjoin F (Set.range A)) ≤ 6 * n - 6 := by
  have hceil := commuting_matrices_finrank_le_ceil (by omega : 3 ≤ 5) hn A hcomm
  rw [gammaBoundConst_five] at hceil
  have harg : (6 : ℝ) * ((n : ℝ) - 1) = ((6 * (n : ℤ) - 6 : ℤ) : ℝ) := by
    push_cast
    ring
  rw [harg, Int.ceil_intCast] at hceil
  omega

end MainTheorem

/-! ### Quantitative Three-Generator Bound (`cor:quanttriple`) -/

section QuantitativeTriple

/-- **Quantitative 3-generator regularized rank bound (`cor:quanttriple`, `eq:triplecorrection`)**:
over an infinite field $\mathbb{F}$, any nonzero finite-dimensional commutative unital
$\mathbb{F}$-algebra $R$ generated by at most three elements satisfies
$\frac{D}{2} + \frac{\sqrt{D}}{\sqrt{D} + 1} \le \widetilde{g}_{\mathbb{F}}(R)$
where $D = \dim_{\mathbb{F}} R$. -/
theorem regPairingRank_triple_lower_bound {F R : Type*} [Field F] [Infinite F]
    [CommRing R] [Algebra F R] [Nontrivial R] [FiniteDimensional F R]
    (hgen : ∃ gen : Fin 3 → R, Algebra.adjoin F (Set.range gen) = ⊤) :
    (Module.finrank F R : ℝ) / 2 +
        Real.sqrt (Module.finrank F R : ℝ) / (Real.sqrt (Module.finrank F R : ℝ) + 1) ≤
      regPairingRank F R := by
  have hR_pos : 0 < Module.finrank F R := Module.finrank_pos
  have hD_ge1 : (1 : ℝ) ≤ Module.finrank F R := by exact_mod_cast hR_pos
  have hD_pos : (0 : ℝ) < Module.finrank F R := by linarith
  set D : ℝ := (Module.finrank F R : ℝ)
  set a : ℝ := D ^ (-(1 : ℝ) / 2)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hD_pos _
  obtain ⟨hGc, hGm, hGA, hG0, hG1, hFG, hbounds, hint_eq⟩ :=
    canonicalPolygon_properties (by omega : 2 ≤ 3) hgen
  have htail := endpoint_tail_gain (by omega : 2 ≤ 3) hD_ge1 hGc hGm hGA hG0 hG1 hFG hbounds
  rw [hint_eq, gammaBoundConst_three] at htail
  have hder : ∀ x ∈ Set.uIcc (0 : ℝ) a,
      HasDerivAt (fun s : ℝ ↦ s + (1 + s)⁻¹) (endpointKernel 3 x) x := by
    intro x hx
    rw [Set.uIcc_of_le ha_pos.le] at hx
    have hx_nn : 0 ≤ x := hx.1
    have h1x_pos : 0 < 1 + x := by linarith
    have hinv : HasDerivAt (fun s : ℝ ↦ (1 + s)⁻¹) (-1 / (1 + x) ^ 2) x := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 x := (hasDerivAt_id x).const_add 1
      simpa [Pi.inv_def] using (hlin.inv h1x_pos.ne')
    have hsum := (hasDerivAt_id x).add hinv
    have hker : endpointKernel 3 x = 1 + -1 / (1 + x) ^ 2 := by
      rw [endpointKernel_apply]
      have hpow1 : x ^ (2 / (((3 : ℕ) : ℝ) - 1)) = x := by
        norm_num
      have hneg : -(((3 : ℕ) : ℝ) - 1) = -2 := by norm_num
      rw [hpow1, hneg, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg h1x_pos.le, Real.rpow_natCast]
      ring
    rwa [hker]
  have hint_ker : IntervalIntegrable (endpointKernel 3) volume 0 a := by
    have hcont : ContinuousOn (endpointKernel 3) (Set.Icc 0 a) := by
      rw [endpointKernel_def]
      refine continuousOn_const.sub (ContinuousOn.rpow (continuousOn_const.add
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num)))
        continuousOn_const fun x hx ↦ Or.inl ?_)
      have hx0 : 0 ≤ x := hx.1
      positivity
    exact hcont.intervalIntegrable_of_Icc ha_pos.le
  have hint_val : ∫ s in (0 : ℝ)..a, endpointKernel 3 s = a ^ 2 / (1 + a) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint_ker]
    have h1a : 1 + a ≠ 0 := by linarith
    field_simp
    ring
  have ha_eq : a = (Real.sqrt D)⁻¹ := by
    dsimp [a]
    rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hD_pos.le,
      ← Real.sqrt_eq_rpow]
  have ha_sq : D * a ^ 2 = 1 := by
    rw [ha_eq, inv_pow, Real.sq_sqrt hD_pos.le, mul_inv_cancel₀ hD_pos.ne']
  have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
  have hgain_eq : D * ∫ s in (0 : ℝ)..a, endpointKernel 3 s =
      Real.sqrt D / (Real.sqrt D + 1) := by
    rw [hint_val, ← mul_div_assoc, ha_sq, ha_eq]
    field_simp [hsqrt_pos.ne']
  rw [hgain_eq] at htail
  linarith

/-- Strict half-plus-one lower bound $(D + 1) / 2 < \widetilde{g}_{\mathbb{F}}(R)$ for
$D = \dim_{\mathbb{F}} R > 1$ (`cor:quanttriple`). -/
theorem regPairingRank_triple_gt_half_add_one {F R : Type*} [Field F] [Infinite F]
    [CommRing R] [Algebra F R] [Nontrivial R] [FiniteDimensional F R]
    (hD : 1 < Module.finrank F R)
    (hgen : ∃ gen : Fin 3 → R, Algebra.adjoin F (Set.range gen) = ⊤) :
    ((Module.finrank F R : ℝ) + 1) / 2 < regPairingRank F R := by
  have hD_gt1 : (1 : ℝ) < Module.finrank F R := by exact_mod_cast hD
  have hsqrt_gt1 : 1 < Real.sqrt (Module.finrank F R : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hD_gt1
  have hfrac : (1 : ℝ) / 2 < Real.sqrt (Module.finrank F R : ℝ) /
      (Real.sqrt (Module.finrank F R : ℝ) + 1) := by
    rw [div_lt_div_iff₀ zero_lt_two (by linarith)]
    linarith
  have hlow := regPairingRank_triple_lower_bound hgen
  linarith

end QuantitativeTriple

/-! ### Generator Constant Upper and Two-Sided Bounds (`cor:growth`) -/

section GrowthCorollary

private theorem two_le_gammaBoundConst {m : ℕ} (hm : 3 ≤ m) :
    2 ≤ gammaBoundConst m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      rcases lt_or_eq_of_le hm with hm4 | rfl
      · rcases eq_or_lt_of_le (by omega : 4 ≤ m) with rfl | hm5
        · rw [gammaBoundConst_four]
          rw [le_div_iff₀ (by positivity)]
          linarith [Real.pi_lt_four]
        · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
          have hk3 : 3 ≤ k := by omega
          have ih_k := ih k (by omega) hk3
          rw [gammaBoundConst_add_two (by omega)]
          have hratio : 1 ≤ 4 * (k : ℝ) / ((k : ℝ) + 1) := by
            rw [one_le_div (by positivity)]
            have hk_real : (3 : ℝ) ≤ k := by exact_mod_cast hk3
            linarith
          nlinarith
      · rw [gammaBoundConst_three]

private theorem commutingGeneratorConst_pointwise_le (F : Type*) [Field F] {m : ℕ}
    (hm : 3 ≤ m) {n : ℕ} (hn : 1 ≤ n) (A : Fin m → Matrix (Fin n) (Fin n) F)
    (hcomm : ∀ i j, A i * A j = A j * A i) :
    (Module.finrank F (Algebra.adjoin F (Set.range A)) : ℝ) / (n : ℝ) ≤ gammaBoundConst m := by
  have hCm_ge2 : 2 ≤ gammaBoundConst m := two_le_gammaBoundConst hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hle : Module.finrank F (Algebra.adjoin F (Set.range A)) ≤
        Module.finrank F (Matrix (Fin 1) (Fin 1) F) :=
      Submodule.finrank_le (Algebra.adjoin F (Set.range A)).toSubmodule
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, mul_one] at hle
    have hleR : (Module.finrank F (Algebra.adjoin F (Set.range A)) : ℝ) ≤ 1 := by
      exact_mod_cast hle
    simp only [Nat.cast_one, div_one]
    linarith
  · have hlt := commuting_matrices_finrank_lt hm hn2 A hcomm
    have hbound : (Module.finrank F (Algebra.adjoin F (Set.range A)) : ℝ) ≤
        gammaBoundConst m * (n : ℝ) := by
      nlinarith
    exact (div_le_iff₀ hn_pos).mpr hbound

/-- **Upper bound on the generator constant (`cor:growth`)**:
for every field $\mathbb{F}$ and $m \ge 3$, $c_m(\mathbb{F}) \le C_m$. -/
theorem commutingGeneratorConst_le_gammaBoundConst (F : Type*) [Field F] {m : ℕ} (hm : 3 ≤ m) :
    PaperLib.Matrix.commutingGeneratorConst F m ≤ gammaBoundConst m := by
  have hCm_ge2 : 2 ≤ gammaBoundConst m := two_le_gammaBoundConst hm
  exact PaperLib.Matrix.commutingGeneratorConst_le (by linarith) fun n hn A hcomm ↦
    commutingGeneratorConst_pointwise_le F hm hn A hcomm

/-- **Lower bound on the generator constant (`cor:growth`, `eq:twosided`)**:
for every field $\mathbb{F}$ and $m \ge 4$, $L_m \le c_m(\mathbb{F})$. -/
theorem binomLowerBound_le_commutingGeneratorConst (F : Type*) [Field F] {m : ℕ} (hm : 4 ≤ m) :
    (binomLowerBound m : ℝ) ≤ PaperLib.Matrix.commutingGeneratorConst F m := by
  have hbdd : BddAbove { r : ℝ | ∃ (k : ℕ) (_ : 1 ≤ k)
      (B : Fin m → Matrix (Fin k) (Fin k) F), (∀ i j, B i * B j = B j * B i) ∧
        r = (Module.finrank F (Algebra.adjoin F (Set.range B)) : ℝ) / (k : ℝ) } := by
    refine ⟨gammaBoundConst m, ?_⟩
    rintro _ ⟨k, hk, B, hcomm, rfl⟩
    exact commutingGeneratorConst_pointwise_le F (by omega) hk B hcomm
  by_contra! hlt
  obtain ⟨n, hn, A, hcomm, hgt⟩ :=
    exists_commuting_matrices_ratio_gt F hm (PaperLib.Matrix.commutingGeneratorConst F m) hlt
  have hle := PaperLib.Matrix.div_le_commutingGeneratorConst hn A hcomm hbdd
  linarith

/-- Unconditional proof of `Matrix.CommutingAlgebraLowerBoundHyp` for every field $\mathbb{F}$
and $m \ge 0$. -/
theorem commutingAlgebraLowerBoundHyp (F : Type*) [Field F] (m : ℕ) :
    PaperLib.Matrix.CommutingAlgebraLowerBoundHyp F m := by
  rw [PaperLib.Matrix.commutingAlgebraLowerBoundHyp_iff]
  intro hm
  rw [← binomLowerBound_apply]
  exact binomLowerBound_le_commutingGeneratorConst F hm

/-- **Two-sided growth estimate (`cor:growth`, `eq:twosided`)**:
for every field $\mathbb{F}$ and $m \ge 4$, $L_m \le c_m(\mathbb{F}) \le C_m$. -/
theorem commutingGeneratorConst_two_sided (F : Type*) [Field F] {m : ℕ} (hm : 4 ≤ m) :
    (binomLowerBound m : ℝ) ≤ PaperLib.Matrix.commutingGeneratorConst F m ∧
      PaperLib.Matrix.commutingGeneratorConst F m ≤ gammaBoundConst m :=
  ⟨binomLowerBound_le_commutingGeneratorConst F hm,
    commutingGeneratorConst_le_gammaBoundConst F (by omega)⟩

end GrowthCorollary

end Papers.arxiv_2611_11550
