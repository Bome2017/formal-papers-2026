module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trajano Pires da Nóbrega Neto, Antonio
   Aparecido de Andrade, Jéfferson Luiz Rocha Bastos, Robson Ricardo de Araujo, José Carmelo
   Interlando, "Algebraic Lattices Arising from Congruence Submodules in Subfields of $p$-th
   Cyclotomic Fields", arXiv:2608.17056 (v1), https://arxiv.org/abs/2608.17056v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Papers.arxiv_2608_17056.DensityBounds

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Algebra.Module.ZLattice.Basic

/-!
# Explicit Low-Dimensional Algebraic Lattices ($s = 3, 5, 2$)

This module formalizes the three explicit low-dimensional lattice examples and generator matrices
in Subsection 5.3 (*Center density bounds and examples*, lines 358–435 of
`first-paper_versao_17_ago.tex`, `arXiv:2608.17056v1`) under standard Lean axioms:

- **Dimension $3$ ($p = 7, s = 3$)**: the conjugates $t_k = 2 \cos(2 k \pi / 7)$ satisfying
  $t_k^3 + t_k^2 - 2 t_k - 1 = 0$, the generator matrices $B$, $C$, and $A = B C$, the coordinate
  basis characterization of $\tilde{\mathcal{M}}_7$, the linear isometric equivalence from
  $\sigma(\tilde{\mathcal{M}}_7)$ onto $A \mathbb{Z}^3$ for
  $K = \mathbb{Q}(\zeta_7 + \zeta_7^{-1}) \subseteq \mathbb{Q}(\zeta_7)$, exact center density
  $\delta = 1 / (4 \sqrt{2})$, and lattice sphere-packing optimality in $\mathbb{R}^3$.
- **Dimension $5$ ($p = 11, s = 5$)**: the conjugates $t_i = 2 \cos(2^i \pi / 11)$, the generator
  matrices $B$, $C$, and $A = B C$, the coordinate basis characterization of
  $\tilde{\mathcal{M}}_{11}$, the linear isometric equivalence from
  $\sigma(\tilde{\mathcal{M}}_{11})$ onto $A \mathbb{Z}^5$ for
  $K = \mathbb{Q}(\zeta_{11} + \zeta_{11}^{-1}) \subseteq \mathbb{Q}(\zeta_{11})$, and exact
  center density $\delta = 1 / (8 \sqrt{2})$.
- **Dimension $2$ ($p = 3, s = 2$)**: the identity $\mathcal{M}_3 = 3 \mathcal{O}_K$ for
  $K = \mathbb{Q}(\zeta_3)$, exact center density $\delta(\sigma(\mathcal{M}_3)) = 1 / (2\sqrt{3})$,
  the planar generator matrix $A$, the linear isometric equivalence onto $A \mathbb{Z}^2$, exact
  center density $\delta(A \mathbb{Z}^2) = 1 / (2\sqrt{3})$, and lattice sphere-packing optimality
  in $\mathbb{R}^2$.

## Main declarations

- `Papers.arxiv_2608_17056.cosSeven`, `Papers.arxiv_2608_17056.cosSeven_cubic_eq_zero`,
  `Papers.arxiv_2608_17056.exampleSevenMatrixB`, `Papers.arxiv_2608_17056.exampleSevenMatrixC`,
  `Papers.arxiv_2608_17056.exampleSevenMatrixA`,
  `Papers.arxiv_2608_17056.exampleSevenMatrixA_eq_mul`,
  `Papers.arxiv_2608_17056.mem_vecSubmoduleMtilde_seven_iff`,
  `Papers.arxiv_2608_17056.exists_linearIsometryEquiv_exampleSeven`,
  `Papers.arxiv_2608_17056.centerDensity_submoduleMtilde_seven`,
  `Papers.arxiv_2608_17056.centerDensity_exampleSevenMatrixA`,
  `Papers.arxiv_2608_17056.isDensestLattice_exampleSevenMatrixA`.
- `Papers.arxiv_2608_17056.cosEleven`, `Papers.arxiv_2608_17056.exampleElevenMatrixB`,
  `Papers.arxiv_2608_17056.exampleElevenMatrixC`,
  `Papers.arxiv_2608_17056.exampleElevenMatrixA`,
  `Papers.arxiv_2608_17056.mem_vecSubmoduleMtilde_eleven_iff`,
  `Papers.arxiv_2608_17056.exists_linearIsometryEquiv_exampleEleven`,
  `Papers.arxiv_2608_17056.centerDensity_submoduleMtilde_eleven`,
  `Papers.arxiv_2608_17056.centerDensity_exampleElevenMatrixA`.
- `Papers.arxiv_2608_17056.vecSubmoduleMp_three_eq`,
  `Papers.arxiv_2608_17056.submoduleMp_three_eq_smul_top`,
  `Papers.arxiv_2608_17056.centerDensity_submoduleMp_three`,
  `Papers.arxiv_2608_17056.exampleThreeMatrixA`,
  `Papers.arxiv_2608_17056.exists_linearIsometryEquiv_exampleThree`,
  `Papers.arxiv_2608_17056.centerDensity_exampleThreeMatrixA`,
  `Papers.arxiv_2608_17056.isDensestLattice_exampleThreeMatrixA`.

## Source correspondence

Corresponds to Subsection 5.3 (lines 358–435) of `first-paper_versao_17_ago.tex`
(`arXiv:2608.17056v1`).

## Formalization Notes

None in this slice.
-/

public section

open Algebra IntermediateField IsCyclotomicExtension Module NumberField Polynomial
open scoped Matrix Pointwise

namespace Papers.arxiv_2608_17056

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance instFactPrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩

/-! ### Shared Embedding and Isometric Transport Helpers -/

section SharedHelpers

private lemma pow_mod_eq_pow_of_pow_eq_one {M : Type*} [Monoid M] {p : ℕ} {ω : M}
    (hω : ω ^ p = 1) (n : ℕ) : ω ^ (n % p) = ω ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, hω, one_pow, one_mul]

private noncomputable def reindexEuclid {m n : ℕ} (e : Fin m ≃ Fin n) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun v := WithLp.toLp 2 (fun j ↦ v (e.symm j))
  invFun v := WithLp.toLp 2 (fun i ↦ v (e i))
  left_inv v := by ext i; simp
  right_inv v := by ext j; simp
  map_add' u v := by ext j; simp
  map_smul' c v := by ext j; simp
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Fintype.sum_equiv e.symm (fun j ↦ ‖v (e.symm j)‖ ^ 2) (fun i ↦ ‖v i‖ ^ 2) fun _ ↦ rfl

private lemma reindexEuclid_apply {m n : ℕ} (e : Fin m ≃ Fin n)
    (v : EuclideanSpace ℝ (Fin m)) (j : Fin n) :
    (reindexEuclid e v).ofLp j = v.ofLp (e.symm j) := rfl

private lemma discreteTopology_of_linearIsometryEquiv {m n : ℕ} (hm : m = n)
    (L₁ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) [DiscreteTopology L₁]
    (L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (U : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hU : U '' (L₁ : Set (EuclideanSpace ℝ (Fin m))) = (L₂ : Set (EuclideanSpace ℝ (Fin n)))) :
    DiscreteTopology L₂ := by
  subst hm
  have hsim : ZLattice.AreSimilar L₂ L₁ := ⟨1, one_pos, U, by rw [one_smul, hU]⟩
  exact hsim.discreteTopology

private lemma isZLattice_and_centerDensity_eq_of_linearIsometryEquiv {m n : ℕ} (hn : 0 < n)
    (hm : m = n) (L₁ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) [DiscreteTopology L₁]
    [IsZLattice ℝ L₁] (L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L₂]
    (U : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hU : U '' (L₁ : Set (EuclideanSpace ℝ (Fin m))) = (L₂ : Set (EuclideanSpace ℝ (Fin n)))) :
    IsZLattice ℝ L₂ ∧ ZLattice.centerDensity L₂ = ZLattice.centerDensity L₁ := by
  subst hm
  have hsim : ZLattice.AreSimilar L₂ L₁ := ⟨1, one_pos, U, by rw [one_smul, hU]⟩
  have : IsZLattice ℝ L₂ := hsim.isZLattice
  exact ⟨‹_›, hsim.centerDensity_eq hn⟩

private noncomputable def cyclotomicComplexAlgHom {p : ℕ} [Fact p.Prime]
    {L : Type*} [Field L] [Algebra ℚ L] [IsCyclotomicExtension {p} ℚ L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) : L →ₐ[ℚ] ℂ := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  let pb : PowerBasis ℚ L := hζ.powerBasis ℚ
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hω : IsPrimitiveRoot ω p := Complex.isPrimitiveRoot_exp p hp0
  have hmin : minpoly ℚ pb.gen = Polynomial.cyclotomic p ℚ := by
    rw [IsPrimitiveRoot.powerBasis_gen]
    exact (hζ.minpoly_eq_cyclotomic_of_irreducible
      (Polynomial.cyclotomic.irreducible_rat hp_pos)).symm
  have haeval : Polynomial.aeval ω (minpoly ℚ pb.gen) = 0 := by
    rw [hmin, Polynomial.aeval_def, ← Polynomial.eval_map,
      Polynomial.map_cyclotomic p (algebraMap ℚ ℂ)]
    exact hω.isRoot_cyclotomic hp_pos
  exact pb.lift ω haeval

private lemma cyclotomicComplexAlgHom_zeta {p : ℕ} [Fact p.Prime]
    {L : Type*} [Field L] [Algebra ℚ L] [IsCyclotomicExtension {p} ℚ L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) :
    cyclotomicComplexAlgHom hζ ζ = Complex.exp (2 * Real.pi * Complex.I / p) := by
  dsimp only [cyclotomicComplexAlgHom]
  have hgen : (hζ.powerBasis ℚ).gen = ζ := IsPrimitiveRoot.powerBasis_gen ℚ hζ
  simpa [hgen] using PowerBasis.lift_gen (hζ.powerBasis ℚ)
    (Complex.exp (2 * Real.pi * Complex.I / p)) _

private lemma exp_zeta_pow_eq {p : ℕ} (k : ℕ) :
    (Complex.exp (2 * Real.pi * Complex.I / p)) ^ k =
      Complex.exp (((2 * (k : ℝ) * Real.pi / p : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma re_exp_zeta_pow_add_conj {p : ℕ} (hp0 : p ≠ 0) {a b : ℕ} (hab : p ∣ a + b) :
    ((Complex.exp (2 * Real.pi * Complex.I / p)) ^ a +
      (Complex.exp (2 * Real.pi * Complex.I / p)) ^ b).re =
      2 * Real.cos (2 * (a : ℝ) * Real.pi / p) := by
  obtain ⟨m, hm⟩ := hab
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hωp : ω ^ p = 1 := (Complex.isPrimitiveRoot_exp p hp0).pow_eq_one
  have hω0 : ω ≠ 0 := Complex.exp_ne_zero _
  have hb_eq : ω ^ b = (ω ^ a)⁻¹ := by
    apply mul_left_cancel₀ (pow_ne_zero a hω0)
    rw [← pow_add, hm, pow_mul, hωp, one_pow, mul_inv_cancel₀ (pow_ne_zero a hω0)]
  have hnorm : ‖ω ^ a‖ = 1 := by
    rw [exp_zeta_pow_eq, Complex.norm_exp_ofReal_mul_I]
  have hinv_re : ((ω ^ a)⁻¹).re = (ω ^ a).re := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm, one_pow, inv_one, Complex.ofReal_one,
      mul_one, Complex.conj_re]
  change (ω ^ a + ω ^ b).re = _
  rw [hb_eq, Complex.add_re, hinv_re, exp_zeta_pow_eq, Complex.exp_ofReal_mul_I_re]
  ring

private noncomputable def subfieldComplexEmb {p : ℕ} [Fact p.Prime]
    {L : Type*} [Field L] [NumberField L] [IsCyclotomicExtension {p} ℚ L]
    (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) (r : ℕ) : K →+* ℂ :=
  (cyclotomicComplexAlgHom hζ).toRingHom.comp
    (K.val.toRingHom.comp (thetaGen K u hu ^ r).toAlgHom.toRingHom)

private lemma subfieldComplexEmb_apply {p : ℕ} [Fact p.Prime]
    {L : Type*} [Field L] [NumberField L] [IsCyclotomicExtension {p} ℚ L]
    (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) (r : ℕ) (x : K) :
    subfieldComplexEmb K hζ u hu r x =
      cyclotomicComplexAlgHom hζ (((thetaGen K u hu ^ r) x : K) : L) := rfl

private noncomputable def subfieldComplexEmbEquiv {p : ℕ} [Fact p.Prime]
    {L : Type*} [Field L] [NumberField L] [IsCyclotomicExtension {p} ℚ L]
    (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) :
    Fin (Module.finrank ℚ K) ≃ (K →+* ℂ) := by
  let f : Fin (Module.finrank ℚ K) → (K →+* ℂ) := fun i ↦ subfieldComplexEmb K hζ u hu (i : ℕ)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hpow : thetaGen K u hu ^ (i : ℕ) = thetaGen K u hu ^ (j : ℕ) := by
      ext x
      have hx := RingHom.congr_fun hij x
      dsimp only [f, subfieldComplexEmb_apply] at hx
      exact (cyclotomicComplexAlgHom hζ).injective hx
    have hord := orderOf_thetaGen K u hu
    have hi : (i : ℕ) < orderOf (thetaGen K u hu) := by rw [hord]; exact i.2
    have hj : (j : ℕ) < orderOf (thetaGen K u hu) := by rw [hord]; exact j.2
    exact Fin.ext (pow_injOn_Iio_orderOf hi hj hpow)
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, ?_⟩)
  rw [Fintype.card_fin, NumberField.Embeddings.card K ℂ]

private lemma subfieldComplexEmbEquiv_apply {p : ℕ} [Fact p.Prime]
    {L : Type*} [Field L] [NumberField L] [IsCyclotomicExtension {p} ℚ L]
    (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) (i : Fin (Module.finrank ℚ K)) :
    subfieldComplexEmbEquiv K hζ u hu i = subfieldComplexEmb K hζ u hu (i : ℕ) := rfl

private lemma exists_isometry_canonicalLattice_eq_colLattice_of_totallyReal
    {p n : ℕ} [Fact p.Prime] {L : Type*} [Field L] [NumberField L]
    [IsCyclotomicExtension {p} ℚ L] (K : IntermediateField ℚ L) [IsTotallyReal K]
    (hdeg : Module.finrank ℚ K = n) {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) (α : ℤ)
    (B : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin n) (Fin n) ℤ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A = B * C.map (Int.castRingHom ℝ))
    (hB : ∀ r c : Fin n,
      (subfieldComplexEmb K hζ u hu (r : ℕ)
        ((thetaGen K u hu ^ (c : ℕ)) (traceGen K ζ))).re = B r c)
    (hC : ∀ x : Fin n → ℤ, x ∈ vecSubmoduleMtilde p n α ↔ ∃ z : Fin n → ℤ, C *ᵥ z = x) :
    ∃ U : EuclideanSpace ℝ (Fin (Module.finrank ℚ K)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      U '' (canonicalLattice K (submoduleMtilde K hζ u hu α) : Set _) =
        (A.euclideanColLattice : Set _) := by
  obtain ⟨U₀, hU₀⟩ := exists_linearIsometryEquiv_of_isTotallyReal K
    (subfieldComplexEmbEquiv K hζ u hu)
  let e : Fin (Module.finrank ℚ K) ≃ Fin n := finCongr hdeg
  let U := U₀.trans (reindexEuclid e)
  have hU_coord : ∀ (a : Fin (Module.finrank ℚ K) → ℤ) (r : Fin n),
      (U (canonicalEmbedding K ((coordIso K hζ u hu a : 𝓞 K) : K))).ofLp r =
        (B *ᵥ fun c : Fin n ↦ (a (e.symm c) : ℝ)) r := by
    intro a r
    change (reindexEuclid e (U₀ (canonicalEmbedding K ((coordIso K hζ u hu a : 𝓞 K) : K)))).ofLp
      r = _
    rw [reindexEuclid_apply, hU₀]
    change (subfieldComplexEmbEquiv K hζ u hu (e.symm r)
      ((coordIso K hζ u hu a : 𝓞 K) : K)).re = _
    have hemb : subfieldComplexEmbEquiv K hζ u hu (e.symm r) =
        subfieldComplexEmb K hζ u hu (r : ℕ) := by
      rw [subfieldComplexEmbEquiv_apply, finCongr_symm_apply_coe]
    rw [hemb, coordIso_apply, map_sum, Complex.re_sum, Matrix.mulVec, dotProduct]
    refine Fintype.sum_equiv e _ _ fun i ↦ ?_
    have hsmul : subfieldComplexEmb K hζ u hu (r : ℕ)
        (a i • (thetaGen K u hu ^ (i : ℕ)) (traceGen K ζ)) =
        (a i : ℂ) * subfieldComplexEmb K hζ u hu (r : ℕ)
          ((thetaGen K u hu ^ (i : ℕ)) (traceGen K ζ)) := by
      rw [map_zsmul, zsmul_eq_mul]
    rw [hsmul, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero,
      show (i : ℕ) = ((e i : Fin n) : ℕ) from (finCongr_apply_coe hdeg i).symm, hB r (e i),
      e.symm_apply_apply, mul_comm]
  have hmem_tilde : ∀ a : Fin (Module.finrank ℚ K) → ℤ,
      a ∈ vecSubmoduleMtilde p (Module.finrank ℚ K) α ↔
        (fun c : Fin n ↦ a (e.symm c)) ∈ vecSubmoduleMtilde p n α := by
    intro a
    rw [mem_vecSubmoduleMtilde_iff, mem_vecSubmoduleMtilde_iff, mem_vecSubmoduleMp_iff,
      mem_vecSubmoduleMp_iff]
    refine and_congr ?_ ?_
    · constructor
      · intro ha i hi
        have hi' : ((e.symm i : Fin (Module.finrank ℚ K)) : ℕ) ≤ Module.finrank ℚ K / 2 := by
          rwa [finCongr_symm_apply_coe, hdeg]
        have hdot : (fun c : Fin n ↦ a (e.symm c)) ⬝ᵥ muVec n α i =
            a ⬝ᵥ muVec (Module.finrank ℚ K) α (e.symm i) := by
          rw [dotProduct, dotProduct]
          exact Fintype.sum_equiv e.symm _ _ fun c ↦ by
            rw [muVec_apply, muVec_apply, finCongr_symm_apply_coe, finCongr_symm_apply_coe]
        rw [hdot]
        exact ha (e.symm i) hi'
      · intro ha i hi
        have hi' : ((e i : Fin n) : ℕ) ≤ n / 2 := by rwa [finCongr_apply_coe, ← hdeg]
        have hdot : a ⬝ᵥ muVec (Module.finrank ℚ K) α i =
            (fun c : Fin n ↦ a (e.symm c)) ⬝ᵥ muVec n α (e i) := by
          rw [dotProduct, dotProduct]
          exact Fintype.sum_equiv e _ _ fun k ↦ by
            rw [e.symm_apply_apply, muVec_apply, muVec_apply, finCongr_apply_coe,
              finCongr_apply_coe]
        rw [hdot]
        exact ha (e i) hi'
    · have hsum : (∑ k : Fin (Module.finrank ℚ K), a k) = ∑ c : Fin n, a (e.symm c) :=
        Fintype.sum_equiv e _ _ fun k ↦ by rw [e.symm_apply_apply]
      rw [hsum]
  refine ⟨U, ?_⟩
  ext w
  rw [Set.mem_image, SetLike.mem_coe, Matrix.mem_euclideanColLattice_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, mem_canonicalLattice_iff] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    let a := (coordIso K hζ u hu).symm x
    have ha : a ∈ vecSubmoduleMtilde p (Module.finrank ℚ K) α := by
      rw [submoduleMtilde_def, Submodule.mem_map] at hx
      obtain ⟨a', ha', ha'x⟩ := hx
      have heq : a' = a := by
        dsimp only [a]; rw [← ha'x]; exact ((coordIso K hζ u hu).symm_apply_apply a').symm
      rwa [← heq]
    obtain ⟨z, hz⟩ := (hC _).mp ((hmem_tilde a).mp ha)
    refine ⟨z, ?_⟩
    ext r
    have hx_eq : coordIso K hζ u hu a = x := (coordIso K hζ u hu).apply_symm_apply x
    have hcast : (fun c : Fin n ↦ (a (e.symm c) : ℝ)) =
        C.map (Int.castRingHom ℝ) *ᵥ fun j : Fin n ↦ (z j : ℝ) := by
      ext c
      have hzc := congrFun hz c
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom] at hzc ⊢
      exact_mod_cast hzc.symm
    symm
    rw [← hx_eq, hU_coord a r, hcast, Matrix.mulVec_mulVec, ← hA]
  · rintro ⟨z, rfl⟩
    let b : Fin n → ℤ := C *ᵥ z
    have hb : b ∈ vecSubmoduleMtilde p n α := (hC b).mpr ⟨z, rfl⟩
    let a : Fin (Module.finrank ℚ K) → ℤ := fun i ↦ b (e i)
    have ha : a ∈ vecSubmoduleMtilde p (Module.finrank ℚ K) α := by
      refine (hmem_tilde a).mpr ?_
      simpa [a] using hb
    let x : 𝓞 K := coordIso K hζ u hu a
    have hx : x ∈ submoduleMtilde K hζ u hu α := by
      rw [submoduleMtilde_def, Submodule.mem_map]
      exact ⟨a, ha, rfl⟩
    refine ⟨canonicalEmbedding K (x : K),
      (mem_canonicalLattice_iff _).mpr ⟨x, hx, rfl⟩, ?_⟩
    ext r
    have hcast : (fun c : Fin n ↦ (a (e.symm c) : ℝ)) =
        C.map (Int.castRingHom ℝ) *ᵥ fun j : Fin n ↦ (z j : ℝ) := by
      ext c
      simp only [a, e.apply_symm_apply, b, Matrix.mulVec, dotProduct, Matrix.map_apply,
        Int.coe_castRingHom]
      push_cast
      rfl
    rw [hU_coord a r, hcast, Matrix.mulVec_mulVec, ← hA]

end SharedHelpers

/-! ### Dimension $3$ ($p = 7, s = 3$): Maximal Real Subfield of $\mathbb{Q}(\zeta_7)$ -/

section DimensionThreeSeven

private lemma two_cos_mul_sin (a b : ℝ) :
    2 * Real.cos a * Real.sin b = Real.sin (a + b) - Real.sin (a - b) := by
  rw [Real.sin_add, Real.sin_sub]
  ring

/-- The three algebraic conjugates $t_k = 2 \cos(2 k \pi / 7)$ ($k = 1, 2, 3$) of
$\zeta_7 + \zeta_7^{-1}$. -/
noncomputable def cosSeven (i : Fin 3) : ℝ :=
  2 * Real.cos ((2 * ((i : ℕ) + 1) : ℝ) * Real.pi / 7)

theorem cosSeven_def :
    cosSeven = fun i : Fin 3 ↦ 2 * Real.cos ((2 * ((i : ℕ) + 1) : ℝ) * Real.pi / 7) := by rfl

@[simp]
theorem cosSeven_apply (i : Fin 3) :
    cosSeven i = 2 * Real.cos ((2 * ((i : ℕ) + 1) : ℝ) * Real.pi / 7) := by rfl

/-- Each $t_k = 2 \cos(2 k \pi / 7)$ is a root of $X^3 + X^2 - 2 X - 1 = 0$. -/
theorem cosSeven_cubic_eq_zero (i : Fin 3) :
    cosSeven i ^ 3 + cosSeven i ^ 2 - 2 * cosSeven i - 1 = 0 := by
  let k : ℕ := (i : ℕ) + 1
  let θ : ℝ := (2 * (k : ℝ)) * Real.pi / 7
  have hcos : cosSeven i = 2 * Real.cos θ := by simp [cosSeven_apply, θ, k]
  rw [hcos]
  have hcheb : ((2 * Real.cos θ) ^ 3 + (2 * Real.cos θ) ^ 2 - 2 * (2 * Real.cos θ) - 1) *
      Real.sin (θ / 2) =
      (1 + 2 * Real.cos θ + 2 * Real.cos (2 * θ) + 2 * Real.cos (3 * θ)) *
        Real.sin (θ / 2) := by
    rw [Real.cos_two_mul, Real.cos_three_mul]
    ring
  have ht1 : 2 * Real.cos θ * Real.sin (θ / 2) =
      Real.sin (3 * (θ / 2)) - Real.sin (θ / 2) := by
    simpa [show θ + θ / 2 = 3 * (θ / 2) by ring, show θ - θ / 2 = θ / 2 by ring] using
      two_cos_mul_sin θ (θ / 2)
  have ht2 : 2 * Real.cos (2 * θ) * Real.sin (θ / 2) =
      Real.sin (5 * (θ / 2)) - Real.sin (3 * (θ / 2)) := by
    simpa [show 2 * θ + θ / 2 = 5 * (θ / 2) by ring, show 2 * θ - θ / 2 = 3 * (θ / 2) by ring]
      using two_cos_mul_sin (2 * θ) (θ / 2)
  have ht3 : 2 * Real.cos (3 * θ) * Real.sin (θ / 2) =
      Real.sin (7 * (θ / 2)) - Real.sin (5 * (θ / 2)) := by
    simpa [show 3 * θ + θ / 2 = 7 * (θ / 2) by ring, show 3 * θ - θ / 2 = 5 * (θ / 2) by ring]
      using two_cos_mul_sin (3 * θ) (θ / 2)
  have h7 : Real.sin (7 * (θ / 2)) = 0 := by
    have heq : 7 * (θ / 2) = (k : ℝ) * Real.pi := by dsimp only [θ]; ring
    rw [heq]
    exact Real.sin_nat_mul_pi k
  have hprod : ((2 * Real.cos θ) ^ 3 + (2 * Real.cos θ) ^ 2 - 2 * (2 * Real.cos θ) - 1) *
      Real.sin (θ / 2) = 0 := by linarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_pos (i : ℕ)
  have hk3 : (k : ℝ) ≤ 3 := by exact_mod_cast Nat.succ_le_of_lt i.2
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin_pos : 0 < Real.sin (θ / 2) := by
    refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
    · dsimp only [θ]; positivity
    · dsimp only [θ]; nlinarith
  exact (mul_eq_zero.mp hprod).resolve_right hsin_pos.ne'

/-- Generator matrix $B = (t_{(r+c) \bmod 3 + 1})_{r,c}$ of the ring of integers
$\mathcal{O}_{\mathbb{Q}(\zeta_7 + \zeta_7^{-1})}$ under the canonical embedding. -/
noncomputable def exampleSevenMatrixB : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r c : Fin 3 ↦ cosSeven ⟨((r : ℕ) + (c : ℕ)) % 3, Nat.mod_lt _ (by decide)⟩

theorem exampleSevenMatrixB_def :
    exampleSevenMatrixB =
      Matrix.of fun r c : Fin 3 ↦ cosSeven ⟨((r : ℕ) + (c : ℕ)) % 3, Nat.mod_lt _ (by decide)⟩ := by
  rfl

@[simp]
theorem exampleSevenMatrixB_apply (r c : Fin 3) :
    exampleSevenMatrixB r c =
      cosSeven ⟨((r : ℕ) + (c : ℕ)) % 3, Nat.mod_lt _ (by decide)⟩ := by rfl

/-- Upper-triangular integer transition matrix $C$ for a $\mathbb{Z}$-basis of
$\tilde{\mathcal{M}}_7$ relative to $\{t, \theta(t), \theta^2(t)\}$. -/
def exampleSevenMatrixC : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![14, 7, 2], ![0, 7, -3], ![0, 0, 1]]

theorem exampleSevenMatrixC_def :
    exampleSevenMatrixC = Matrix.of ![![14, 7, 2], ![0, 7, -3], ![0, 0, 1]] := by rfl

/-- Explicit generator matrix $A$ of the three-dimensional lattice $\sigma(\tilde{\mathcal{M}}_7)$
associated with $p = 7$. -/
noncomputable def exampleSevenMatrixA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![14 * cosSeven 0, 7 * (cosSeven 0 + cosSeven 1),
        2 * cosSeven 0 - 3 * cosSeven 1 + cosSeven 2],
      ![14 * cosSeven 1, 7 * (cosSeven 1 + cosSeven 2),
        2 * cosSeven 1 - 3 * cosSeven 2 + cosSeven 0],
      ![14 * cosSeven 2, 7 * (cosSeven 2 + cosSeven 0),
        2 * cosSeven 2 - 3 * cosSeven 0 + cosSeven 1]]

theorem exampleSevenMatrixA_def :
    exampleSevenMatrixA =
      Matrix.of
        ![![14 * cosSeven 0, 7 * (cosSeven 0 + cosSeven 1),
            2 * cosSeven 0 - 3 * cosSeven 1 + cosSeven 2],
          ![14 * cosSeven 1, 7 * (cosSeven 1 + cosSeven 2),
            2 * cosSeven 1 - 3 * cosSeven 2 + cosSeven 0],
          ![14 * cosSeven 2, 7 * (cosSeven 2 + cosSeven 0),
            2 * cosSeven 2 - 3 * cosSeven 0 + cosSeven 1]] := by rfl

/-- Matrix factorization $A = B C$ for the $p = 7$ lattice generator matrix. -/
theorem exampleSevenMatrixA_eq_mul :
    exampleSevenMatrixA = exampleSevenMatrixB * exampleSevenMatrixC.map (Int.castRingHom ℝ) := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [exampleSevenMatrixA_def, exampleSevenMatrixC_def, Matrix.mul_apply,
      Fin.sum_univ_three] <;> ring

/-- Coordinate vectors in $\mathrm{vecSubmoduleMtilde}(7, 3, 9)$ are precisely the integer linear
combinations of the columns of `exampleSevenMatrixC`. -/
theorem mem_vecSubmoduleMtilde_seven_iff {x : Fin 3 → ℤ} :
    x ∈ vecSubmoduleMtilde 7 3 9 ↔ ∃ z : Fin 3 → ℤ, exampleSevenMatrixC *ᵥ z = x := by
  rw [mem_vecSubmoduleMtilde_iff, mem_vecSubmoduleMp_iff]
  constructor
  · rintro ⟨hmp, h2⟩
    have h0 := hmp 0 (by decide)
    have h1 := hmp 1 (by decide)
    simp only [dotProduct, Fin.sum_univ_three, muVec_apply, Fin.val_zero, Fin.val_one,
      Fin.val_two] at h0 h1 h2
    obtain ⟨k0, hk0⟩ := h0
    obtain ⟨k1, hk1⟩ := h1
    obtain ⟨k2, hk2⟩ := h2
    let z₂ : ℤ := x 2
    let z₁ : ℤ := (x 1 + 3 * x 2) / 7
    let z₀ : ℤ := (x 0 - 7 * z₁ - 2 * x 2) / 14
    refine ⟨![z₀, z₁, z₂], ?_⟩
    ext j
    fin_cases j <;>
      simp [exampleSevenMatrixC_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, z₀, z₁, z₂] <;>
      omega
  · rintro ⟨z, rfl⟩
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · rcases (show (i : ℕ) = 0 ∨ (i : ℕ) = 1 by omega) with hi0 | hi1
      · have hi_eq : i = 0 := Fin.ext hi0
        subst hi_eq
        refine ⟨2 * z 0 + 2 * z 1, ?_⟩
        simp [exampleSevenMatrixC_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, muVec_apply]
        ring
      · have hi_eq : i = 1 := Fin.ext hi1
        subst hi_eq
        refine ⟨2 * z 0 + 10 * z 1 + 8 * z 2, ?_⟩
        simp [exampleSevenMatrixC_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, muVec_apply]
        ring
    · refine ⟨7 * z 0 + 7 * z 1, ?_⟩
      simp [exampleSevenMatrixC_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring

private lemma isPrimitiveRoot_nine_zmod_seven : IsPrimitiveRoot ((9 : ℤ) : ZMod 7) 3 := by
  refine IsPrimitiveRoot.mk_of_lt ((9 : ℤ) : ZMod 7) (by decide) (by decide) fun l hl0 hl3 ↦ ?_
  interval_cases l <;> decide

/-- Linear isometric equivalence mapping $\sigma(\tilde{\mathcal{M}}_7)$ for
$K = \mathbb{Q}(\zeta_7 + \zeta_7^{-1}) \subseteq L$ onto the column lattice of
`exampleSevenMatrixA`. -/
theorem exists_linearIsometryEquiv_exampleSeven {L : Type*} [Field L] [NumberField L]
    [IsCyclotomicExtension {7} ℚ L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ 7) (hu : orderOf ((5 : ℕ) : ZMod 7) = 7 - 1) :
    ∃ U : EuclideanSpace ℝ (Fin (Module.finrank ℚ (maxRealCyclotomicSubfield ζ))) ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ (Fin 3),
      U '' (canonicalLattice (maxRealCyclotomicSubfield ζ)
        (submoduleMtilde (maxRealCyclotomicSubfield ζ) hζ 5 hu 9) : Set _) =
        (exampleSevenMatrixA.euclideanColLattice : Set _) := by
  let K := maxRealCyclotomicSubfield ζ
  have hs3 : Module.finrank ℚ K = 3 := finrank_maxRealCyclotomicSubfield (p := 7) hζ (by decide)
  have hreal : IsTotallyReal K :=
    isTotallyReal_of_even (p := 7) K (Or.inr (by rw [hs3]; exact ⟨1, by decide⟩))
  refine exists_isometry_canonicalLattice_eq_colLattice_of_totallyReal K hs3 hζ 5 hu 9
    exampleSevenMatrixB exampleSevenMatrixC exampleSevenMatrixA exampleSevenMatrixA_eq_mul
    (fun r c ↦ ?_) (fun _ ↦ mem_vecSubmoduleMtilde_seven_iff)
  obtain ⟨m, hm⟩ : ∃ m : Fin 3, m = ⟨((r : ℕ) + (c : ℕ)) % 3, Nat.mod_lt _ (by decide)⟩ :=
    ⟨_, rfl⟩
  have hord : orderOf (thetaGen K 5 hu) = 3 := (orderOf_thetaGen K 5 hu).trans hs3
  have hpow : (thetaGen K 5 hu ^ (r : ℕ)) ((thetaGen K 5 hu ^ (c : ℕ)) (traceGen K ζ)) =
      (thetaGen K 5 hu ^ (m : ℕ)) (traceGen K ζ) := by
    rw [← AlgEquiv.mul_apply, ← pow_add, ← pow_mod_orderOf, hord, hm]
  rw [subfieldComplexEmb_apply, hpow, coe_thetaGen_pow_traceGen K hζ 5 hu (m : ℕ), hs3,
    show (7 - 1) / 3 = 2 by decide, Finset.sum_range_succ, Finset.sum_range_one, map_add,
    map_pow, map_pow, cyclotomicComplexAlgHom_zeta hζ, exampleSevenMatrixB_apply, ← hm]
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 7)
  have hω7 : ω ^ 7 = 1 := (Complex.isPrimitiveRoot_exp 7 (by decide)).pow_eq_one
  change (ω ^ 5 ^ (0 * 3 + (m : ℕ)) + ω ^ 5 ^ (1 * 3 + (m : ℕ))).re = cosSeven m
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 by fin_cases m <;> simp) with rfl | rfl | rfl
  · rw [Fin.val_zero, ← pow_mod_eq_pow_of_pow_eq_one hω7 (5 ^ (0 * 3 + 0)),
      ← pow_mod_eq_pow_of_pow_eq_one hω7 (5 ^ (1 * 3 + 0)),
      show 5 ^ (0 * 3 + 0) % 7 = 1 by decide, show 5 ^ (1 * 3 + 0) % 7 = 6 by decide]
    simpa [cosSeven_apply] using
      re_exp_zeta_pow_add_conj (p := 7) (by decide) (a := 1) (b := 6) ⟨1, by decide⟩
  · rw [Fin.val_one, ← pow_mod_eq_pow_of_pow_eq_one hω7 (5 ^ (0 * 3 + 1)),
      ← pow_mod_eq_pow_of_pow_eq_one hω7 (5 ^ (1 * 3 + 1)),
      show 5 ^ (0 * 3 + 1) % 7 = 5 by decide, show 5 ^ (1 * 3 + 1) % 7 = 2 by decide, add_comm]
    simpa [cosSeven_apply, show (1 : ℝ) + 1 = 2 by norm_num] using
      re_exp_zeta_pow_add_conj (p := 7) (by decide) (a := 2) (b := 5) ⟨1, by decide⟩
  · rw [Fin.val_two, ← pow_mod_eq_pow_of_pow_eq_one hω7 (5 ^ (0 * 3 + 2)),
      ← pow_mod_eq_pow_of_pow_eq_one hω7 (5 ^ (1 * 3 + 2)),
      show 5 ^ (0 * 3 + 2) % 7 = 4 by decide, show 5 ^ (1 * 3 + 2) % 7 = 3 by decide, add_comm]
    simpa [cosSeven_apply, show (2 : ℝ) + 1 = 3 by norm_num] using
      re_exp_zeta_pow_add_conj (p := 7) (by decide) (a := 3) (b := 4) ⟨1, by decide⟩

/-- Exact center density $\delta(\sigma(\tilde{\mathcal{M}}_7)) = 1 / (4 \sqrt{2})$ on the maximal
real subfield of $\mathbb{Q}(\zeta_7)$. -/
theorem centerDensity_submoduleMtilde_seven {L : Type*} [Field L] [NumberField L]
    [IsCyclotomicExtension {7} ℚ L] {ζ : L} (hζ : IsPrimitiveRoot ζ 7) (u : ℕ)
    (hu : orderOf (u : ZMod 7) = 7 - 1) {α : ℤ} (hα : IsPrimitiveRoot (α : ZMod 7) 3) :
    ZLattice.centerDensity (canonicalLattice (maxRealCyclotomicSubfield ζ)
      (submoduleMtilde (maxRealCyclotomicSubfield ζ) hζ u hu α)) = 1 / (4 * Real.sqrt 2) := by
  have hs3 : Module.finrank ℚ (maxRealCyclotomicSubfield ζ) = 3 :=
    finrank_maxRealCyclotomicSubfield (p := 7) hζ (by decide)
  exact centerDensity_submoduleMtilde_eq_of_finrank_three (maxRealCyclotomicSubfield ζ)
    hζ u hu hs3 (hs3 ▸ hα)

/-- Exact center density $\delta(A \mathbb{Z}^3) = 1 / (4 \sqrt{2})$ of the explicit $p = 7$
generator-matrix lattice. -/
theorem centerDensity_exampleSevenMatrixA :
    ZLattice.centerDensity exampleSevenMatrixA.euclideanColLattice = 1 / (4 * Real.sqrt 2) := by
  have : IsCyclotomicExtension {7} ℚ (CyclotomicField 7 ℚ) :=
    CyclotomicField.isCyclotomicExtension 7 ℚ
  have : NumberField (CyclotomicField 7 ℚ) :=
    IsCyclotomicExtension.numberField {7} ℚ (CyclotomicField 7 ℚ)
  let ζ : CyclotomicField 7 ℚ := IsCyclotomicExtension.zeta 7 ℚ (CyclotomicField 7 ℚ)
  have hζ : IsPrimitiveRoot ζ 7 := IsCyclotomicExtension.zeta_spec 7 ℚ (CyclotomicField 7 ℚ)
  have hu := orderOf_five_zmod_seven
  have hs3 : Module.finrank ℚ (maxRealCyclotomicSubfield ζ) = 3 :=
    finrank_maxRealCyclotomicSubfield (p := 7) hζ (by decide)
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_exampleSeven hζ hu
  let L₁ := canonicalLattice (maxRealCyclotomicSubfield ζ)
    (submoduleMtilde (maxRealCyclotomicSubfield ζ) hζ 5 hu 9)
  have hdt : DiscreteTopology exampleSevenMatrixA.euclideanColLattice :=
    discreteTopology_of_linearIsometryEquiv hs3 L₁ exampleSevenMatrixA.euclideanColLattice U hU
  obtain ⟨_, hcd⟩ := isZLattice_and_centerDensity_eq_of_linearIsometryEquiv (by decide) hs3 L₁
    exampleSevenMatrixA.euclideanColLattice U hU
  rw [hcd]
  exact centerDensity_submoduleMtilde_seven hζ 5 hu isPrimitiveRoot_nine_zmod_seven

/-- The explicit $p = 7$ lattice `exampleSevenMatrixA.euclideanColLattice` is a densest lattice in
$\mathbb{R}^3$. -/
theorem isDensestLattice_exampleSevenMatrixA :
    ZLattice.IsDensestLattice exampleSevenMatrixA.euclideanColLattice := by
  have : IsCyclotomicExtension {7} ℚ (CyclotomicField 7 ℚ) :=
    CyclotomicField.isCyclotomicExtension 7 ℚ
  have : NumberField (CyclotomicField 7 ℚ) :=
    IsCyclotomicExtension.numberField {7} ℚ (CyclotomicField 7 ℚ)
  let ζ : CyclotomicField 7 ℚ := IsCyclotomicExtension.zeta 7 ℚ (CyclotomicField 7 ℚ)
  have hζ : IsPrimitiveRoot ζ 7 := IsCyclotomicExtension.zeta_spec 7 ℚ (CyclotomicField 7 ℚ)
  have hu := orderOf_five_zmod_seven
  have hs3 : Module.finrank ℚ (maxRealCyclotomicSubfield ζ) = 3 :=
    finrank_maxRealCyclotomicSubfield (p := 7) hζ (by decide)
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_exampleSeven hζ hu
  let L₁ := canonicalLattice (maxRealCyclotomicSubfield ζ)
    (submoduleMtilde (maxRealCyclotomicSubfield ζ) hζ 5 hu 9)
  have : DiscreteTopology exampleSevenMatrixA.euclideanColLattice :=
    discreteTopology_of_linearIsometryEquiv hs3 L₁ exampleSevenMatrixA.euclideanColLattice U hU
  have : IsZLattice ℝ exampleSevenMatrixA.euclideanColLattice :=
    (isZLattice_and_centerDensity_eq_of_linearIsometryEquiv (by decide) hs3 L₁
      exampleSevenMatrixA.euclideanColLattice U hU).1
  exact (ZLattice.isDensestLattice_fin_three_iff _).mpr centerDensity_exampleSevenMatrixA

end DimensionThreeSeven

/-! ### Dimension $5$ ($p = 11, s = 5$): Maximal Real Subfield of $\mathbb{Q}(\zeta_{11})$ -/

section DimensionFiveEleven

/-- The five algebraic conjugates $t_i = 2 \cos(2^i \pi / 11)$ ($i = 1, \dots, 5$) of
$\zeta_{11} + \zeta_{11}^{-1}$. -/
noncomputable def cosEleven (i : Fin 5) : ℝ :=
  2 * Real.cos ((2 : ℝ) ^ ((i : ℕ) + 1) * Real.pi / 11)

theorem cosEleven_def :
    cosEleven = fun i : Fin 5 ↦ 2 * Real.cos ((2 : ℝ) ^ ((i : ℕ) + 1) * Real.pi / 11) := by rfl

@[simp]
theorem cosEleven_apply (i : Fin 5) :
    cosEleven i = 2 * Real.cos ((2 : ℝ) ^ ((i : ℕ) + 1) * Real.pi / 11) := by rfl

/-- Generator matrix $B = (t_{(r+c) \bmod 5 + 1})_{r,c}$ of the ring of integers
$\mathcal{O}_{\mathbb{Q}(\zeta_{11} + \zeta_{11}^{-1})}$ under the canonical embedding. -/
noncomputable def exampleElevenMatrixB : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun r c : Fin 5 ↦ cosEleven ⟨((r : ℕ) + (c : ℕ)) % 5, Nat.mod_lt _ (by decide)⟩

theorem exampleElevenMatrixB_def :
    exampleElevenMatrixB = Matrix.of fun r c : Fin 5 ↦
      cosEleven ⟨((r : ℕ) + (c : ℕ)) % 5, Nat.mod_lt _ (by decide)⟩ := by
  rfl

@[simp]
theorem exampleElevenMatrixB_apply (r c : Fin 5) :
    exampleElevenMatrixB r c =
      cosEleven ⟨((r : ℕ) + (c : ℕ)) % 5, Nat.mod_lt _ (by decide)⟩ := by rfl

/-- Upper-triangular integer transition matrix $C$ for a $\mathbb{Z}$-basis of
$\tilde{\mathcal{M}}_{11}$ relative to $\{t, \theta(t), \theta^2(t), \theta^3(t), \theta^4(t)\}$.
-/
def exampleElevenMatrixC : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of
    ![![22, 11, 11, 13, 9],
      ![0, 11, 0, 7, 6],
      ![0, 0, 11, 1, 6],
      ![0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 1]]

theorem exampleElevenMatrixC_def :
    exampleElevenMatrixC =
      Matrix.of
        ![![22, 11, 11, 13, 9],
          ![0, 11, 0, 7, 6],
          ![0, 0, 11, 1, 6],
          ![0, 0, 0, 1, 0],
          ![0, 0, 0, 0, 1]] := by rfl

/-- Explicit generator matrix $A = B C$ of the five-dimensional lattice
$\sigma(\tilde{\mathcal{M}}_{11})$ associated with $p = 11$. -/
noncomputable def exampleElevenMatrixA : Matrix (Fin 5) (Fin 5) ℝ :=
  exampleElevenMatrixB * exampleElevenMatrixC.map (Int.castRingHom ℝ)

theorem exampleElevenMatrixA_def :
    exampleElevenMatrixA =
      exampleElevenMatrixB * exampleElevenMatrixC.map (Int.castRingHom ℝ) := by rfl

private lemma col_mem_vecSubmoduleMtilde_eleven (j : Fin 5) :
    exampleElevenMatrixC.col j ∈ vecSubmoduleMtilde 11 5 4 := by
  rw [mem_vecSubmoduleMtilde_iff, mem_vecSubmoduleMp_iff]
  fin_cases j <;>
    refine ⟨fun i hi ↦ ?_, by
      norm_num [exampleElevenMatrixC_def, Matrix.col, Fin.sum_univ_five]⟩ <;>
    (have hi' : (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ (i : ℕ) = 2 := by omega
     rcases hi' with h0 | h1 | h2
     · rw [show i = 0 from Fin.ext h0]
       norm_num [exampleElevenMatrixC_def, Matrix.col, dotProduct, Fin.sum_univ_five, muVec_apply]
     · rw [show i = 1 from Fin.ext h1]
       norm_num [exampleElevenMatrixC_def, Matrix.col, dotProduct, Fin.sum_univ_five, muVec_apply]
     · rw [show i = 2 from Fin.ext h2]
       norm_num [exampleElevenMatrixC_def, Matrix.col, dotProduct, Fin.sum_univ_five, muVec_apply])

/-- Coordinate vectors in $\mathrm{vecSubmoduleMtilde}(11, 5, 4)$ are precisely the integer linear
combinations of the columns of `exampleElevenMatrixC`. -/
theorem mem_vecSubmoduleMtilde_eleven_iff {x : Fin 5 → ℤ} :
    x ∈ vecSubmoduleMtilde 11 5 4 ↔ ∃ z : Fin 5 → ℤ, exampleElevenMatrixC *ᵥ z = x := by
  constructor
  · intro hx
    let w : Fin 5 → ℤ :=
      x - x 3 • exampleElevenMatrixC.col 3 - x 4 • exampleElevenMatrixC.col 4
    have hw : w ∈ vecSubmoduleMtilde 11 5 4 :=
      Submodule.sub_mem _ (Submodule.sub_mem _ hx
        (Submodule.smul_mem _ (x 3) (col_mem_vecSubmoduleMtilde_eleven 3)))
        (Submodule.smul_mem _ (x 4) (col_mem_vecSubmoduleMtilde_eleven 4))
    have hw0 : w 0 = x 0 - 13 * x 3 - 9 * x 4 := by
      simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      change x 0 - x 3 * 13 - x 4 * 9 = x 0 - 13 * x 3 - 9 * x 4; ring
    have hw1 : w 1 = x 1 - 7 * x 3 - 6 * x 4 := by
      simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      change x 1 - x 3 * 7 - x 4 * 6 = x 1 - 7 * x 3 - 6 * x 4; ring
    have hw2 : w 2 = x 2 - x 3 - 6 * x 4 := by
      simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      change x 2 - x 3 * 1 - x 4 * 6 = x 2 - x 3 - 6 * x 4; ring
    have hw3 : w 3 = 0 := by
      simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      change x 3 - x 3 * 1 - x 4 * 0 = 0; ring
    have hw4 : w 4 = 0 := by
      simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      change x 4 - x 3 * 0 - x 4 * 1 = 0; ring
    rw [mem_vecSubmoduleMtilde_iff, mem_vecSubmoduleMp_iff] at hw
    obtain ⟨hmp, ⟨m2, hm2⟩⟩ := hw
    obtain ⟨q0, hq0⟩ := hmp 0 (by decide)
    obtain ⟨q1, hq1⟩ := hmp 1 (by decide)
    obtain ⟨q2, hq2⟩ := hmp 2 (by decide)
    simp only [dotProduct, Fin.sum_univ_five, muVec_apply, hw3, hw4] at hq0 hq1 hq2 hm2
    change w 0 * 1 + w 1 * 1 + w 2 * 1 + 0 * 1 + 0 * 1 = 11 * q0 at hq0
    change w 0 * 1 + w 1 * 4 + w 2 * 16 + 0 * 64 + 0 * 256 = 11 * q1 at hq1
    change w 0 * 1 + w 1 * 16 + w 2 * 256 + 0 * 4096 + 0 * 65536 = 11 * q2 at hq2
    change w 0 + w 1 + w 2 + 0 + 0 = 2 * m2 at hm2
    let z₂ : ℤ := 3 * q2 - 15 * q1 + 12 * q0 - 49 * w 2
    have hz₂ : 11 * z₂ = w 2 := by dsimp only [z₂]; linarith
    let z₁ : ℤ := 4 * q1 - 4 * q0 - 60 * z₂ - w 1
    have hz₁ : 11 * z₁ = w 1 := by dsimp only [z₁]; linarith
    let z₀ : ℤ := 6 * q0 - m2 - z₁ - z₂
    have hz₀ : 22 * z₀ + 11 * z₁ + 11 * z₂ = w 0 := by dsimp only [z₀]; linarith
    refine ⟨![z₀, z₁, z₂, x 3, x 4], ?_⟩
    ext r
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by fin_cases r <;> simp) with
      rfl | rfl | rfl | rfl | rfl
    · change 22 * z₀ + 11 * z₁ + 11 * z₂ + 13 * x 3 + 9 * x 4 = x 0; linarith
    · change 0 * z₀ + 11 * z₁ + 0 * z₂ + 7 * x 3 + 6 * x 4 = x 1; linarith
    · change 0 * z₀ + 0 * z₁ + 11 * z₂ + 1 * x 3 + 6 * x 4 = x 2; linarith
    · change 0 * z₀ + 0 * z₁ + 0 * z₂ + 1 * x 3 + 0 * x 4 = x 3; linarith
    · change 0 * z₀ + 0 * z₁ + 0 * z₂ + 0 * x 3 + 1 * x 4 = x 4; linarith
  · rintro ⟨z, rfl⟩
    have hsum_col : exampleElevenMatrixC *ᵥ z = ∑ j : Fin 5, z j • exampleElevenMatrixC.col j := by
      ext r
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, mul_comm]
    rw [hsum_col]
    exact (vecSubmoduleMtilde 11 5 4).sum_mem fun j _ ↦
      (vecSubmoduleMtilde 11 5 4).smul_mem (z j) (col_mem_vecSubmoduleMtilde_eleven j)

private lemma isPrimitiveRoot_four_zmod_eleven : IsPrimitiveRoot ((4 : ℤ) : ZMod 11) 5 := by
  refine IsPrimitiveRoot.mk_of_lt ((4 : ℤ) : ZMod 11) (by decide) (by decide) fun l hl0 hl5 ↦ ?_
  interval_cases l <;> decide

private lemma orderOf_two_zmod_eleven : orderOf ((2 : ℕ) : ZMod 11) = 11 - 1 := by
  rw [orderOf_eq_iff (by decide)]
  refine ⟨by decide, fun m hm10 hm0 ↦ ?_⟩
  interval_cases m <;> decide

/-- Linear isometric equivalence mapping $\sigma(\tilde{\mathcal{M}}_{11})$ for
$K = \mathbb{Q}(\zeta_{11} + \zeta_{11}^{-1}) \subseteq L$ onto the column lattice of
`exampleElevenMatrixA`. -/
theorem exists_linearIsometryEquiv_exampleEleven {L : Type*} [Field L] [NumberField L]
    [IsCyclotomicExtension {11} ℚ L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ 11) (hu : orderOf ((2 : ℕ) : ZMod 11) = 11 - 1) :
    ∃ U : EuclideanSpace ℝ (Fin (Module.finrank ℚ (maxRealCyclotomicSubfield ζ))) ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ (Fin 5),
      U '' (canonicalLattice (maxRealCyclotomicSubfield ζ)
        (submoduleMtilde (maxRealCyclotomicSubfield ζ) hζ 2 hu 4) : Set _) =
        (exampleElevenMatrixA.euclideanColLattice : Set _) := by
  let K := maxRealCyclotomicSubfield ζ
  have hs5 : Module.finrank ℚ K = 5 := finrank_maxRealCyclotomicSubfield (p := 11) hζ (by decide)
  have hreal : IsTotallyReal K :=
    isTotallyReal_of_even (p := 11) K (Or.inr (by rw [hs5]; exact ⟨1, by decide⟩))
  refine exists_isometry_canonicalLattice_eq_colLattice_of_totallyReal K hs5 hζ 2 hu 4
    exampleElevenMatrixB exampleElevenMatrixC exampleElevenMatrixA exampleElevenMatrixA_def
    (fun r c ↦ ?_) (fun _ ↦ mem_vecSubmoduleMtilde_eleven_iff)
  let m : Fin 5 := ⟨((r : ℕ) + (c : ℕ)) % 5, Nat.mod_lt _ (by decide)⟩
  have hord : orderOf (thetaGen K 2 hu) = 5 := (orderOf_thetaGen K 2 hu).trans hs5
  have hpow : (thetaGen K 2 hu ^ (r : ℕ)) ((thetaGen K 2 hu ^ (c : ℕ)) (traceGen K ζ)) =
      (thetaGen K 2 hu ^ (m : ℕ)) (traceGen K ζ) := by
    rw [← AlgEquiv.mul_apply, ← pow_add, ← pow_mod_orderOf, hord]
  rw [subfieldComplexEmb_apply, hpow, coe_thetaGen_pow_traceGen K hζ 2 hu (m : ℕ), hs5,
    show (11 - 1) / 5 = 2 by decide, Finset.sum_range_succ, Finset.sum_range_one, map_add,
    map_pow, map_pow, cyclotomicComplexAlgHom_zeta hζ, exampleElevenMatrixB_apply]
  have hdvd : 11 ∣ 2 ^ (0 * 5 + (m : ℕ)) + 2 ^ (1 * 5 + (m : ℕ)) :=
    ⟨3 * 2 ^ (m : ℕ), by simp only [zero_mul, zero_add, one_mul]; rw [pow_add]; ring⟩
  rw [re_exp_zeta_pow_add_conj (p := 11) (by decide) hdvd, cosEleven_apply]
  simp only [zero_mul, zero_add, Nat.cast_pow, Nat.cast_ofNat, pow_succ']
  rfl

/-- Exact center density $\delta(\sigma(\tilde{\mathcal{M}}_{11})) = 1 / (8 \sqrt{2})$ on the
maximal real subfield of $\mathbb{Q}(\zeta_{11})$. -/
theorem centerDensity_submoduleMtilde_eleven {L : Type*} [Field L] [NumberField L]
    [IsCyclotomicExtension {11} ℚ L] {ζ : L} (hζ : IsPrimitiveRoot ζ 11) (u : ℕ)
    (hu : orderOf (u : ZMod 11) = 11 - 1) :
    ZLattice.centerDensity (canonicalLattice (maxRealCyclotomicSubfield ζ)
      (submoduleMtilde (maxRealCyclotomicSubfield ζ) hζ u hu 4)) = 1 / (8 * Real.sqrt 2) := by
  have hs5 : Module.finrank ℚ (maxRealCyclotomicSubfield ζ) = 5 :=
    finrank_maxRealCyclotomicSubfield (p := 11) hζ (by decide)
  exact centerDensity_submoduleMtilde_eq_of_finrank_five (maxRealCyclotomicSubfield ζ)
    hζ u hu hs5 (hs5 ▸ isPrimitiveRoot_four_zmod_eleven)

/-- Exact center density $\delta(A \mathbb{Z}^5) = 1 / (8 \sqrt{2})$ of the explicit $p = 11$
generator-matrix lattice. -/
theorem centerDensity_exampleElevenMatrixA :
    ZLattice.centerDensity exampleElevenMatrixA.euclideanColLattice = 1 / (8 * Real.sqrt 2) := by
  have : IsCyclotomicExtension {11} ℚ (CyclotomicField 11 ℚ) :=
    CyclotomicField.isCyclotomicExtension 11 ℚ
  have : NumberField (CyclotomicField 11 ℚ) :=
    IsCyclotomicExtension.numberField {11} ℚ (CyclotomicField 11 ℚ)
  let ζ : CyclotomicField 11 ℚ := IsCyclotomicExtension.zeta 11 ℚ (CyclotomicField 11 ℚ)
  have hζ : IsPrimitiveRoot ζ 11 := IsCyclotomicExtension.zeta_spec 11 ℚ (CyclotomicField 11 ℚ)
  have hu := orderOf_two_zmod_eleven
  have hs5 : Module.finrank ℚ (maxRealCyclotomicSubfield ζ) = 5 :=
    finrank_maxRealCyclotomicSubfield (p := 11) hζ (by decide)
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_exampleEleven hζ hu
  let L₁ := canonicalLattice (maxRealCyclotomicSubfield ζ)
    (submoduleMtilde (maxRealCyclotomicSubfield ζ) hζ 2 hu 4)
  have hdt : DiscreteTopology exampleElevenMatrixA.euclideanColLattice :=
    discreteTopology_of_linearIsometryEquiv hs5 L₁ exampleElevenMatrixA.euclideanColLattice U hU
  obtain ⟨_, hcd⟩ := isZLattice_and_centerDensity_eq_of_linearIsometryEquiv (by decide) hs5 L₁
    exampleElevenMatrixA.euclideanColLattice U hU
  rw [hcd]
  exact centerDensity_submoduleMtilde_eleven hζ 2 hu

end DimensionFiveEleven

/-! ### Dimension $2$ ($p = 3, s = 2$): Cyclotomic Field $\mathbb{Q}(\zeta_3)$ -/

section DimensionTwoThree

private lemma finrank_top_cyclotomic_three {L : Type*} [Field L] [NumberField L]
    [IsCyclotomicExtension {3} ℚ L] :
    Module.finrank ℚ (⊤ : IntermediateField ℚ L) = 2 := by
  rw [IntermediateField.finrank_top',
    IsCyclotomicExtension.finrank L (Polynomial.cyclotomic.irreducible_rat (n := 3) (by decide))]
  decide

private lemma isPrimitiveRoot_two_zmod_three : IsPrimitiveRoot ((2 : ℤ) : ZMod 3) 2 := by
  refine IsPrimitiveRoot.mk_of_lt ((2 : ℤ) : ZMod 3) (by decide) (by decide) fun l hl0 hl2 ↦ ?_
  interval_cases l; decide

private lemma orderOf_two_zmod_three : orderOf ((2 : ℕ) : ZMod 3) = 3 - 1 := by
  rw [orderOf_eq_iff (by decide)]
  refine ⟨by decide, fun m hm2 hm0 ↦ ?_⟩
  interval_cases m; decide

/-- At $p = 3, s = 2, \alpha = 2$, the coordinate congruence submodule
$\mathrm{vecSubmoduleMp}(3, 2, 2)$ equals $3 \mathbb{Z}^2$. -/
theorem vecSubmoduleMp_three_eq :
    vecSubmoduleMp 3 2 2 = (3 : ℤ) • (⊤ : Submodule ℤ (Fin 2 → ℤ)) := by
  ext x
  rw [mem_vecSubmoduleMp_iff, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · intro hx
    have h0 := hx 0 (by decide)
    have h1 := hx 1 (by decide)
    simp only [dotProduct, Fin.sum_univ_two, muVec_apply, Fin.val_zero, Fin.val_one] at h0 h1
    obtain ⟨k0, hk0⟩ := h0
    obtain ⟨k1, hk1⟩ := h1
    refine ⟨![x 0 / 3, x 1 / 3], trivial, ?_⟩
    ext j
    fin_cases j <;> simp <;> omega
  · rintro ⟨y, -, rfl⟩ i _
    refine ⟨y 0 + y 1 * 2 ^ (i : ℕ), ?_⟩
    simp [dotProduct, Fin.sum_univ_two, muVec_apply]
    ring

/-- At $p = 3$ and $K = \top$ ($L = \mathbb{Q}(\zeta_3)$), the congruence submodule $\mathcal{M}_3$
equals $3 \mathcal{O}_K$. -/
theorem submoduleMp_three_eq_smul_top {L : Type*} [Field L] [NumberField L]
    [IsCyclotomicExtension {3} ℚ L] {ζ : L} (hζ : IsPrimitiveRoot ζ 3)
    (hu : orderOf ((2 : ℕ) : ZMod 3) = 3 - 1) :
    submoduleMp (⊤ : IntermediateField ℚ L) hζ 2 hu 2 =
      (3 : ℤ) • (⊤ : Submodule ℤ (𝓞 (⊤ : IntermediateField ℚ L))) := by
  have hs2 : Module.finrank ℚ (⊤ : IntermediateField ℚ L) = 2 := finrank_top_cyclotomic_three
  let e : Fin (Module.finrank ℚ (⊤ : IntermediateField ℚ L)) ≃ Fin 2 := finCongr hs2
  ext x
  rw [mem_submoduleMp_iff, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · intro hx
    let a := (coordIso (⊤ : IntermediateField ℚ L) hζ 2 hu).symm x
    have hb : (fun j : Fin 2 ↦ a (e.symm j)) ∈ vecSubmoduleMp 3 2 2 := by
      rw [mem_vecSubmoduleMp_iff] at hx ⊢
      intro i hi
      have hi' : ((e.symm i : Fin _) : ℕ) ≤ Module.finrank ℚ (⊤ : IntermediateField ℚ L) / 2 := by
        rwa [finCongr_symm_apply_coe, hs2]
      have hdot : (fun j : Fin 2 ↦ a (e.symm j)) ⬝ᵥ muVec 2 2 i =
          a ⬝ᵥ muVec (Module.finrank ℚ (⊤ : IntermediateField ℚ L)) 2 (e.symm i) := by
        rw [dotProduct, dotProduct]
        exact Fintype.sum_equiv e.symm _ _ fun j ↦ by
          rw [muVec_apply, muVec_apply, finCongr_symm_apply_coe, finCongr_symm_apply_coe]
      rw [hdot]
      exact hx (e.symm i) hi'
    rw [vecSubmoduleMp_three_eq, Submodule.mem_smul_pointwise_iff_exists] at hb
    obtain ⟨y, -, hy⟩ := hb
    let c : Fin (Module.finrank ℚ (⊤ : IntermediateField ℚ L)) → ℤ := fun k ↦ y (e k)
    refine ⟨coordIso (⊤ : IntermediateField ℚ L) hζ 2 hu c, trivial, ?_⟩
    rw [← map_zsmul]
    have hca : (3 : ℤ) • c = a := by
      ext k
      have hyk := congrFun hy (e k)
      simpa [c] using hyk
    rw [hca]
    exact (coordIso (⊤ : IntermediateField ℚ L) hζ 2 hu).apply_symm_apply x
  · rintro ⟨y, -, rfl⟩
    rw [map_zsmul, mem_vecSubmoduleMp_iff]
    intro i _
    refine ⟨∑ k, (coordIso (⊤ : IntermediateField ℚ L) hζ 2 hu).symm y k *
      muVec (Module.finrank ℚ (⊤ : IntermediateField ℚ L)) 2 i k, ?_⟩
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Pi.smul_apply, zsmul_eq_mul]
    push_cast
    ring

/-- Exact center density $\delta(\sigma(\mathcal{M}_3)) = 1 / (2 \sqrt{3})$ for
$K = \mathbb{Q}(\zeta_3)$. -/
theorem centerDensity_submoduleMp_three {L : Type*} [Field L] [NumberField L]
    [IsCyclotomicExtension {3} ℚ L] {ζ : L} (hζ : IsPrimitiveRoot ζ 3)
    (hu : orderOf ((2 : ℕ) : ZMod 3) = 3 - 1) :
    ZLattice.centerDensity (canonicalLattice (⊤ : IntermediateField ℚ L)
      (submoduleMp (⊤ : IntermediateField ℚ L) hζ 2 hu 2)) = 1 / (2 * Real.sqrt 3) := by
  have hs2 : Module.finrank ℚ (⊤ : IntermediateField ℚ L) = 2 := finrank_top_cyclotomic_three
  exact centerDensity_submoduleMp_eq_of_prime_three_finrank_two rfl (⊤ : IntermediateField ℚ L)
    hζ 2 hu hs2 (hs2 ▸ isPrimitiveRoot_two_zmod_three)

/-- Explicit planar generator matrix $A$ of the hexagonal lattice $\sigma(\mathcal{M}_3)$ associated
with $p = 3, s = 2$. -/
noncomputable def exampleThreeMatrixA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![3, -3 / 2], ![0, 3 * Real.sqrt 3 / 2]]

theorem exampleThreeMatrixA_def :
    exampleThreeMatrixA = Matrix.of ![![3, -3 / 2], ![0, 3 * Real.sqrt 3 / 2]] := by rfl

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]
  ring

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_three]

private lemma cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
  rw [show 4 * Real.pi / 3 = Real.pi + Real.pi / 3 by ring, Real.cos_add, Real.cos_pi,
    Real.sin_pi, Real.cos_pi_div_three]
  ring

private lemma sin_four_pi_div_three : Real.sin (4 * Real.pi / 3) = -Real.sqrt 3 / 2 := by
  rw [show 4 * Real.pi / 3 = Real.pi + Real.pi / 3 by ring, Real.sin_add, Real.sin_pi,
    Real.cos_pi, Real.sin_pi_div_three]
  ring

/-- Linear isometric equivalence mapping $\sigma(\mathcal{M}_3)$ for
$K = \top \subseteq L$ ($L / \mathbb{Q}$ cyclotomic of level $3$) onto the column lattice of
`exampleThreeMatrixA`. -/
theorem exists_linearIsometryEquiv_exampleThree {L : Type*} [Field L] [NumberField L]
    [IsCyclotomicExtension {3} ℚ L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ 3) (hu : orderOf ((2 : ℕ) : ZMod 3) = 3 - 1) :
    ∃ U : EuclideanSpace ℝ
          (Fin (Module.finrank ℚ (⊤ : IntermediateField ℚ L))) ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ (Fin 2),
      U '' (canonicalLattice (⊤ : IntermediateField ℚ L)
        (submoduleMp (⊤ : IntermediateField ℚ L) hζ 2 hu 2) : Set _) =
        (exampleThreeMatrixA.euclideanColLattice : Set _) := by
  let K : IntermediateField ℚ L := ⊤
  have hs2 : Module.finrank ℚ K = 2 := finrank_top_cyclotomic_three
  have hcomp : IsTotallyComplex K :=
    isTotallyComplex_of_odd (p := 3) K (by decide) (by rw [hs2]; exact odd_one)
  let φ : K →+* ℂ := subfieldComplexEmb K hζ 2 hu 0
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_of_fin_two_complex K hs2 φ
  let e : Fin (Module.finrank ℚ K) ≃ Fin 2 := finCongr hs2
  have hφ_b0 : φ ((thetaGen K 2 hu ^ 0) (traceGen K ζ)) =
      ((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [subfieldComplexEmb_apply, pow_zero, AlgEquiv.one_apply, AlgEquiv.one_apply,
      coe_traceGen_eq_sum K hζ 2 hu, hs2, show (3 - 1) / 2 = 1 by decide,
      Finset.range_one, Finset.sum_singleton, zero_mul, pow_zero, pow_one,
      cyclotomicComplexAlgHom_zeta hζ]
    have hexp0 := (exp_zeta_pow_eq (p := 3) 1).trans
      (Complex.exp_ofReal_mul_I (2 * ((1 : ℕ) : ℝ) * Real.pi / (3 : ℕ)))
    rw [show 2 * ((1 : ℕ) : ℝ) * Real.pi / (3 : ℕ) = 2 * Real.pi / 3 by norm_num] at hexp0
    simpa [cos_two_pi_div_three, sin_two_pi_div_three] using hexp0
  have hφ_b1 : φ ((thetaGen K 2 hu ^ 1) (traceGen K ζ)) =
      ((-1 / 2 : ℝ) : ℂ) + ((-Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [subfieldComplexEmb_apply, pow_zero, AlgEquiv.one_apply,
      coe_thetaGen_pow_traceGen K hζ 2 hu 1, hs2, show (3 - 1) / 2 = 1 by decide,
      Finset.range_one, Finset.sum_singleton, zero_mul, zero_add, pow_one, map_pow,
      cyclotomicComplexAlgHom_zeta hζ]
    have hexp := (exp_zeta_pow_eq (p := 3) 2).trans
      (Complex.exp_ofReal_mul_I (2 * ((2 : ℕ) : ℝ) * Real.pi / (3 : ℕ)))
    rw [show 2 * ((2 : ℕ) : ℝ) * Real.pi / (3 : ℕ) = 4 * Real.pi / 3 by norm_num] at hexp
    simpa [cos_four_pi_div_three, sin_four_pi_div_three] using hexp
  have hφ_coord : ∀ y : Fin 2 → ℤ,
      φ ((coordIso K hζ 2 hu (fun i ↦ 3 * y (e i)) : 𝓞 K) : K) =
        (((-3 / 2 : ℝ) * (y 0 : ℝ) - (3 / 2 : ℝ) * (y 1 : ℝ) : ℝ) : ℂ) +
          (((3 * Real.sqrt 3 / 2 : ℝ) * ((y 0 : ℝ) - (y 1 : ℝ)) : ℝ) : ℂ) * Complex.I := by
    intro y
    rw [coordIso_apply, map_sum]
    have hsum : (∑ i : Fin (Module.finrank ℚ K),
        φ ((3 * y (e i)) • (thetaGen K 2 hu ^ (i : ℕ)) (traceGen K ζ))) =
        ∑ j : Fin 2, φ ((3 * y j) • (thetaGen K 2 hu ^ (j : ℕ)) (traceGen K ζ)) :=
      Fintype.sum_equiv e _ _ fun i ↦ by rw [finCongr_apply_coe]
    rw [hsum, Fin.sum_univ_two, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul,
      Fin.val_zero, Fin.val_one, hφ_b0, hφ_b1]
    push_cast
    ring
  refine ⟨U, ?_⟩
  ext w
  rw [Set.mem_image, SetLike.mem_coe, Matrix.mem_euclideanColLattice_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, mem_canonicalLattice_iff, submoduleMp_three_eq_smul_top hζ hu] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    rw [Submodule.mem_smul_pointwise_iff_exists] at hx
    obtain ⟨x₀, -, rfl⟩ := hx
    let y : Fin 2 → ℤ := fun j ↦ (coordIso K hζ 2 hu).symm x₀ (e.symm j)
    have hx_eq : (3 : ℤ) • x₀ = coordIso K hζ 2 hu (fun i ↦ 3 * y (e i)) := by
      have hx₀ : x₀ = coordIso K hζ 2 hu (fun i ↦ y (e i)) := by
        symm
        simpa [y] using (coordIso K hζ 2 hu).apply_symm_apply x₀
      conv_lhs => rw [hx₀]
      rw [← map_zsmul]
      rfl
    refine ⟨![-y 1, y 0 - y 1], ?_⟩
    rw [hx_eq, hU]
    have hφy := hφ_coord y
    have hre : (φ ((coordIso K hζ 2 hu (fun i ↦ 3 * y (e i)) : 𝓞 K) : K)).re =
        (-3 / 2 : ℝ) * (y 0 : ℝ) - (3 / 2 : ℝ) * (y 1 : ℝ) := by
      rw [hφy]; simp
    have him : (φ ((coordIso K hζ 2 hu (fun i ↦ 3 * y (e i)) : 𝓞 K) : K)).im =
        (3 * Real.sqrt 3 / 2 : ℝ) * ((y 0 : ℝ) - (y 1 : ℝ)) := by
      rw [hφy]; simp
    ext j
    fin_cases j
    · change (exampleThreeMatrixA *ᵥ fun j ↦ (![-y 1, y 0 - y 1] j : ℝ)) 0 =
        (φ ((coordIso K hζ 2 hu (fun i ↦ 3 * y (e i)) : 𝓞 K) : K)).re
      rw [hre]
      simp [exampleThreeMatrixA_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · change (exampleThreeMatrixA *ᵥ fun j ↦ (![-y 1, y 0 - y 1] j : ℝ)) 1 =
        (φ ((coordIso K hζ 2 hu (fun i ↦ 3 * y (e i)) : 𝓞 K) : K)).im
      rw [him]
      simp [exampleThreeMatrixA_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rintro ⟨z, rfl⟩
    let y : Fin 2 → ℤ := ![z 1 - z 0, -z 0]
    let x₀ : 𝓞 K := coordIso K hζ 2 hu (fun i ↦ y (e i))
    have hx_mem : (3 : ℤ) • x₀ ∈ submoduleMp K hζ 2 hu 2 := by
      rw [submoduleMp_three_eq_smul_top hζ hu, Submodule.mem_smul_pointwise_iff_exists]
      exact ⟨x₀, trivial, rfl⟩
    refine ⟨canonicalEmbedding K (((3 : ℤ) • x₀ : 𝓞 K) : K),
      (mem_canonicalLattice_iff _).mpr ⟨(3 : ℤ) • x₀, hx_mem, rfl⟩, ?_⟩
    have hx_eq : (3 : ℤ) • x₀ = coordIso K hζ 2 hu (fun i ↦ 3 * y (e i)) := by
      rw [← map_zsmul]
      rfl
    rw [hx_eq, hU]
    have hφy := hφ_coord y
    have hre : (φ ((coordIso K hζ 2 hu (fun i ↦ 3 * y (e i)) : 𝓞 K) : K)).re =
        (-3 / 2 : ℝ) * (y 0 : ℝ) - (3 / 2 : ℝ) * (y 1 : ℝ) := by
      rw [hφy]; simp
    have him : (φ ((coordIso K hζ 2 hu (fun i ↦ 3 * y (e i)) : 𝓞 K) : K)).im =
        (3 * Real.sqrt 3 / 2 : ℝ) * ((y 0 : ℝ) - (y 1 : ℝ)) := by
      rw [hφy]; simp
    ext j
    fin_cases j
    · change (φ ((coordIso K hζ 2 hu (fun i ↦ 3 * y (e i)) : 𝓞 K) : K)).re =
        (exampleThreeMatrixA *ᵥ fun j ↦ (z j : ℝ)) 0
      rw [hre]
      simp [exampleThreeMatrixA_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, y]
      ring
    · change (φ ((coordIso K hζ 2 hu (fun i ↦ 3 * y (e i)) : 𝓞 K) : K)).im =
        (exampleThreeMatrixA *ᵥ fun j ↦ (z j : ℝ)) 1
      rw [him]
      simp [exampleThreeMatrixA_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, y]

/-- Exact center density $\delta(A \mathbb{Z}^2) = 1 / (2 \sqrt{3})$ of the explicit $p = 3$
planar generator-matrix lattice. -/
theorem centerDensity_exampleThreeMatrixA :
    ZLattice.centerDensity exampleThreeMatrixA.euclideanColLattice = 1 / (2 * Real.sqrt 3) := by
  have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  have : NumberField (CyclotomicField 3 ℚ) :=
    IsCyclotomicExtension.numberField {3} ℚ (CyclotomicField 3 ℚ)
  let ζ : CyclotomicField 3 ℚ := IsCyclotomicExtension.zeta 3 ℚ (CyclotomicField 3 ℚ)
  have hζ : IsPrimitiveRoot ζ 3 := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  have hu := orderOf_two_zmod_three
  let K : IntermediateField ℚ (CyclotomicField 3 ℚ) := ⊤
  have hs2 : Module.finrank ℚ K = 2 := finrank_top_cyclotomic_three
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_exampleThree hζ hu
  let L₁ := canonicalLattice K (submoduleMp K hζ 2 hu 2)
  have hdt : DiscreteTopology exampleThreeMatrixA.euclideanColLattice :=
    discreteTopology_of_linearIsometryEquiv hs2 L₁ exampleThreeMatrixA.euclideanColLattice U hU
  obtain ⟨_, hcd⟩ := isZLattice_and_centerDensity_eq_of_linearIsometryEquiv (by decide) hs2 L₁
    exampleThreeMatrixA.euclideanColLattice U hU
  rw [hcd]
  exact centerDensity_submoduleMp_three hζ hu

/-- The explicit $p = 3$ planar lattice `exampleThreeMatrixA.euclideanColLattice` is a densest
lattice in $\mathbb{R}^2$. -/
theorem isDensestLattice_exampleThreeMatrixA :
    ZLattice.IsDensestLattice exampleThreeMatrixA.euclideanColLattice := by
  have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  have : NumberField (CyclotomicField 3 ℚ) :=
    IsCyclotomicExtension.numberField {3} ℚ (CyclotomicField 3 ℚ)
  let ζ : CyclotomicField 3 ℚ := IsCyclotomicExtension.zeta 3 ℚ (CyclotomicField 3 ℚ)
  have hζ : IsPrimitiveRoot ζ 3 := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  have hu := orderOf_two_zmod_three
  let K : IntermediateField ℚ (CyclotomicField 3 ℚ) := ⊤
  have hs2 : Module.finrank ℚ K = 2 := finrank_top_cyclotomic_three
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_exampleThree hζ hu
  let L₁ := canonicalLattice K (submoduleMp K hζ 2 hu 2)
  have : DiscreteTopology exampleThreeMatrixA.euclideanColLattice :=
    discreteTopology_of_linearIsometryEquiv hs2 L₁ exampleThreeMatrixA.euclideanColLattice U hU
  have : IsZLattice ℝ exampleThreeMatrixA.euclideanColLattice :=
    (isZLattice_and_centerDensity_eq_of_linearIsometryEquiv (by decide) hs2 L₁
      exampleThreeMatrixA.euclideanColLattice U hU).1
  exact (ZLattice.isDensestLattice_fin_two_iff _).mpr centerDensity_exampleThreeMatrixA

end DimensionTwoThree

end Papers.arxiv_2608_17056
