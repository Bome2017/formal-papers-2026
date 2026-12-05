module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Beckey, Fernando Granha Jeronimo, Pei
   Wu, "An Optimal Analysis of the Product Test", arXiv:2607.21477,
   https://arxiv.org/abs/2607.21477. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21477.Defs

import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Foundations.Quantum.DensityMatrix.PurificationOverlap
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bipartite Schmidt decomposition, overlap, and product-test acceptance

Formalization of the bipartite Schmidt decomposition and Lemma `lem:bipartite` (bipartite overlap
and acceptance) of *An Optimal Analysis of the Product Test* (`arXiv:2607.21477`).

## Main definitions

* `Papers.arxiv_2607_21477.bipartiteEquiv`, `Papers.arxiv_2607_21477.ofBipartiteState`:
  canonical identification between `ℂ^{ιA × ιB}` and `2`-partite states on `bipartiteFamily ιA ιB`.

## Main results

* `Papers.arxiv_2607_21477.exists_schmidt_decomposition`: Schmidt decomposition of any
  finite-dimensional bipartite unit vector.
* `Papers.arxiv_2607_21477.sum_norm_inner_sq_le_of_orthonormal`: finite Bessel inequality.
* `Papers.arxiv_2607_21477.bipartite_overlap_eq_max`: `Overlap_2(|ψ⟩) = max_j λ_j`
  (`lem:bipartite`).
* `Papers.arxiv_2607_21477.bipartite_productTestProb_eq`: `PT_2(|ψ⟩) = (1 + ∑_j λ_j²) / 2`
  (`lem:bipartite`).
-/

public section

namespace Papers.arxiv_2607_21477

open Finset Matrix Cslib.Quantum
open scoped ComplexOrder

/-- **Bipartite Schmidt decomposition**: every finite-dimensional bipartite unit vector
`ψ ∈ ℂ^{ιA × ιB}` expands as `ψ = ∑ i : Fin r, √(λ i) • (a i ⊗ b i)` with strictly positive
squared Schmidt coefficients `λ i > 0` summing to `1` and orthonormal families `a, b`. -/
theorem exists_schmidt_decomposition {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    {ψ : EuclideanSpace ℂ (ιA × ιB)} (hψ : ‖ψ‖ = 1) :
    ∃ (r : ℕ) (lam : Fin r → ℝ) (a : Fin r → EuclideanSpace ℂ ιA)
      (b : Fin r → EuclideanSpace ℂ ιB),
      Orthonormal ℂ a ∧ Orthonormal ℂ b ∧ (∀ i, 0 < lam i) ∧ (∑ i, lam i = 1) ∧
      ψ = ∑ i : Fin r, ((Real.sqrt (lam i) : ℝ) : ℂ) • prodState (a i) (b i) := by
  classical
  let M : Matrix ιA ιB ℂ := coefficients ψ
  let A : Matrix ιA ιA ℂ := M * Mᴴ
  have hA_psd : A.PosSemidef := posSemidef_self_mul_conjTranspose M
  have hA_herm : A.IsHermitian := hA_psd.isHermitian
  let u : OrthonormalBasis ιA ℂ (EuclideanSpace ℂ ιA) := hA_herm.eigenvectorBasis
  let μ : ιA → ℝ := hA_herm.eigenvalues
  have hμ_nonneg : ∀ k, 0 ≤ μ k := hA_psd.eigenvalues_nonneg
  let w : ιA → EuclideanSpace ℂ ιB :=
    fun k => WithLp.toLp 2 fun j => ∑ x : ιA, star ((u k).ofLp x) * M x j
  have hinner_w (k l : ιA) : inner ℂ (w k) (w l) = ((μ k : ℝ) : ℂ) * inner ℂ (u l) (u k) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, w, Pi.star_apply,
      star_sum, star_mul', star_star, sum_mul, mul_sum]
    have hrearr :
        ∑ j : ιB, ∑ x : ιA, ∑ y : ιA,
          star ((u l).ofLp y) * M y j * ((u k).ofLp x * star (M x j)) =
        ∑ y : ιA, (A *ᵥ (u k).ofLp) y * star ((u l).ofLp y) := by
      calc
        ∑ j : ιB, ∑ x : ιA, ∑ y : ιA,
            star ((u l).ofLp y) * M y j * ((u k).ofLp x * star (M x j))
          = ∑ x : ιA, ∑ j : ιB, ∑ y : ιA,
              star ((u l).ofLp y) * M y j * ((u k).ofLp x * star (M x j)) := sum_comm
        _ = ∑ x : ιA, ∑ y : ιA, ∑ j : ιB,
              star ((u l).ofLp y) * M y j * ((u k).ofLp x * star (M x j)) :=
            sum_congr rfl fun _ _ => sum_comm
        _ = ∑ y : ιA, ∑ x : ιA, ∑ j : ιB,
              star ((u l).ofLp y) * M y j * ((u k).ofLp x * star (M x j)) := sum_comm
        _ = ∑ y : ιA, (A *ᵥ (u k).ofLp) y * star ((u l).ofLp y) := by
            refine sum_congr rfl fun y _ => ?_
            simp only [A, mulVec, dotProduct, Matrix.mul_apply, conjTranspose_apply, sum_mul]
            refine sum_congr rfl fun x _ => sum_congr rfl fun j _ => by ring
    rw [hrearr]
    have heig : A *ᵥ (u k).ofLp = ((μ k : ℝ) : ℂ) • (u k).ofLp :=
      (hA_herm.mulVec_eigenvectorBasis k).trans (funext fun y => Complex.real_smul ..)
    rw [heig]
    simp only [Pi.smul_apply, smul_eq_mul]
    refine sum_congr rfl fun y _ => by ring
  have hnorm_w_sq (k : ιA) : ‖w k‖ ^ 2 = μ k := by
    have h := hinner_w k k
    have hu1 : inner ℂ (u k) (u k) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, u.orthonormal.1 k]
      norm_num
    rw [hu1, mul_one] at h
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow]
    simpa only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap] using h
  have hexpand : ψ = ∑ k : ιA, prodState (u k) (w k) := by
    ext ⟨x, j⟩
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    let col : EuclideanSpace ℂ ιA := WithLp.toLp 2 fun a => M a j
    have hcol : col = ∑ k : ιA, inner ℂ (u k) col • u k := (u.sum_repr' col).symm
    have hx := congrArg (fun v : EuclideanSpace ℂ ιA => v.ofLp x) hcol
    rw [WithLp.ofLp_sum, Finset.sum_apply] at hx
    change M x j = ∑ k : ιA, (prodState (u k) (w k)).ofLp (x, j)
    refine hx.trans (sum_congr rfl fun k _ => ?_)
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, prodState_apply, w,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, col]
    rw [mul_comm]
    congr 1
    refine sum_congr rfl fun a _ => mul_comm _ _
  let S : Finset ιA := univ.filter fun k => 0 < μ k
  let eS : Fin S.card ≃ S := (finCongr (Fintype.card_coe S).symm).trans (Fintype.equivFin S).symm
  let r : ℕ := S.card
  let idx : Fin r → ιA := fun i => (eS i).1
  have hidx_inj : Function.Injective idx := fun i j hij => eS.injective (Subtype.ext hij)
  let lam : Fin r → ℝ := fun i => μ (idx i)
  have hlam_pos : ∀ i, 0 < lam i := fun i => (mem_filter.mp (eS i).2).2
  let a : Fin r → EuclideanSpace ℂ ιA := fun i => u (idx i)
  let b : Fin r → EuclideanSpace ℂ ιB :=
    fun i => (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ) • w (idx i)
  have ha_orth : Orthonormal ℂ a := by
    rw [orthonormal_iff_ite]
    intro i j
    have h := (orthonormal_iff_ite.mp u.orthonormal) (idx i) (idx j)
    simpa only [a, hidx_inj.eq_iff] using h
  have hb_orth : Orthonormal ℂ b := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [b, inner_smul_left, inner_smul_right, hinner_w, Complex.conj_ofReal]
    have h := (orthonormal_iff_ite.mp u.orthonormal) (idx j) (idx i)
    rw [h]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one]
      have hpos : 0 < lam i := hlam_pos i
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      have hreal : (Real.sqrt (lam i))⁻¹ * ((Real.sqrt (lam i))⁻¹ * lam i) = 1 := by
        rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
      exact_mod_cast hreal
    · have hji : idx j ≠ idx i := fun h => hij (hidx_inj h.symm)
      simp [hij, hji]
  have hsum_lam : ∑ i : Fin r, lam i = 1 := by
    have htr : ∑ k : ιA, μ k = 1 := by
      have htrace := hA_herm.trace_eq_sum_eigenvalues
      have hA_tr : A.trace = 1 := by
        dsimp only [A, M]
        rw [← partialTraceRight_pureState_eq_coefficients, trace_partialTraceRight,
          (isDensityMatrix_pureState hψ).trace_eq_one]
      rw [hA_tr] at htrace
      apply Complex.ofReal_injective
      simpa [μ, RCLike.ofReal_eq_complex_ofReal] using htrace.symm
    have hzero : ∑ k ∈ univ.filter (fun k => ¬ 0 < μ k), μ k = 0 :=
      sum_eq_zero fun k hk => le_antisymm (not_lt.mp (mem_filter.mp hk).2) (hμ_nonneg k)
    have hS_sum : ∑ k ∈ S, μ k = 1 := by
      have h := sum_filter_add_sum_filter_not univ (fun k => 0 < μ k) μ
      rw [hzero, add_zero, htr] at h
      exact h
    rw [← hS_sum, ← Finset.sum_coe_sort S μ]
    exact Fintype.sum_equiv eS _ _ fun _ => rfl
  have hψ_eq : ψ = ∑ i : Fin r, ((Real.sqrt (lam i) : ℝ) : ℂ) • prodState (a i) (b i) := by
    rw [hexpand, ← sum_filter_add_sum_filter_not univ (fun k => 0 < μ k)]
    have hzero_vec : ∑ k ∈ univ.filter (fun k => ¬ 0 < μ k), prodState (u k) (w k) = 0 := by
      refine sum_eq_zero fun k hk => ?_
      have hμ0 : μ k = 0 := le_antisymm (not_lt.mp (mem_filter.mp hk).2) (hμ_nonneg k)
      have hw0 : w k = 0 := by
        have hsq := hnorm_w_sq k
        rw [hμ0] at hsq
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      ext p
      simp [hw0]
    rw [hzero_vec, add_zero, ← Finset.sum_coe_sort S]
    refine (Fintype.sum_equiv eS _ _ fun i => ?_).symm
    ext p
    have hpos : 0 < lam i := hlam_pos i
    have hsq : Real.sqrt (lam i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    simp only [a, b, idx, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, prodState_apply]
    have hc : ((Real.sqrt (lam i) : ℝ) : ℂ) * (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hsq, Complex.ofReal_one]
    calc
      ((Real.sqrt (lam i) : ℝ) : ℂ) *
          ((u (eS i).1).ofLp p.1 * ((((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ) * (w (eS i).1).ofLp p.2))
        = (((Real.sqrt (lam i) : ℝ) : ℂ) * (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ)) *
          ((u (eS i).1).ofLp p.1 * (w (eS i).1).ofLp p.2) := by ring
      _ = (u (eS i).1).ofLp p.1 * (w (eS i).1).ofLp p.2 := by rw [hc, one_mul]
  exact ⟨r, lam, a, b, ha_orth, hb_orth, hlam_pos, hsum_lam, hψ_eq⟩

/-- The two-register index type family for a bipartite system `ιA × ιB`. -/
abbrev bipartiteFamily.{u} (ιA ιB : Type u) : Fin 2 → Type u
  | ⟨0, _⟩ => ιA
  | ⟨1, _⟩ => ιB

/-- `Fintype` instance on each register of `bipartiteFamily`. -/
instance instFintypeBipartiteFamily.{u} {ιA ιB : Type u} [Fintype ιA] [Fintype ιB]
    (i : Fin 2) : Fintype (bipartiteFamily ιA ιB i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (Fintype ιA)
  | ⟨1, _⟩ => inferInstanceAs (Fintype ιB)

/-- Equivalence between `Fin 2`-indexed bipartite basis tuples and pairs `ιA × ιB`. -/
def bipartiteEquiv.{u} (ιA ιB : Type u) : (∀ i : Fin 2, bipartiteFamily ιA ιB i) ≃ ιA × ιB where
  toFun f := (f 0, f 1)
  invFun p i := match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
  left_inv f := by
    funext i
    fin_cases i <;> rfl
  right_inv p := rfl

theorem bipartiteEquiv_apply.{u} {ιA ιB : Type u} (f : ∀ i : Fin 2, bipartiteFamily ιA ιB i) :
    bipartiteEquiv ιA ιB f = (f 0, f 1) := by
  rfl

theorem bipartiteEquiv_symm_apply_zero.{u} {ιA ιB : Type u} (p : ιA × ιB) :
    (bipartiteEquiv ιA ιB).symm p 0 = p.1 := by
  rfl

theorem bipartiteEquiv_symm_apply_one.{u} {ιA ιB : Type u} (p : ιA × ιB) :
    (bipartiteEquiv ιA ιB).symm p 1 = p.2 := by
  rfl

/-- Embed a bipartite vector `ψ ∈ ℂ^{ιA × ιB}` as a `2`-partite state on
`∀ i : Fin 2, bipartiteFamily ιA ιB i`. -/
noncomputable def ofBipartiteState.{u} {ιA ιB : Type u} (ψ : EuclideanSpace ℂ (ιA × ιB)) :
    EuclideanSpace ℂ (∀ i : Fin 2, bipartiteFamily ιA ιB i) :=
  WithLp.toLp 2 fun f => ψ.ofLp (bipartiteEquiv ιA ιB f)

theorem ofBipartiteState_apply.{u} {ιA ιB : Type u} (ψ : EuclideanSpace ℂ (ιA × ιB))
    (f : ∀ i : Fin 2, bipartiteFamily ιA ιB i) :
    (ofBipartiteState ψ).ofLp f = ψ.ofLp (f 0, f 1) := by
  rfl

theorem norm_ofBipartiteState.{u} {ιA ιB : Type u} [Fintype ιA] [Fintype ιB]
    (ψ : EuclideanSpace ℂ (ιA × ιB)) :
    ‖ofBipartiteState ψ‖ = ‖ψ‖ := by
  have hsq : ‖ofBipartiteState ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_equiv (bipartiteEquiv ιA ιB) _ _ fun _ => rfl
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem inner_ofBipartiteState.{u} {ιA ιB : Type u} [Fintype ιA] [Fintype ιB]
    (ψ φ : EuclideanSpace ℂ (ιA × ιB)) :
    inner ℂ (ofBipartiteState ψ) (ofBipartiteState φ) = inner ℂ ψ φ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
  exact Fintype.sum_equiv (bipartiteEquiv ιA ιB) _ _ fun _ => rfl

/-- Converting a `2`-tuple of local vectors to `ofBipartiteState (prodState (v 0) (v 1))`. -/
theorem multiProdState_two_eq.{u} {ιA ιB : Type u}
    (v : ∀ i : Fin 2, EuclideanSpace ℂ (bipartiteFamily ιA ιB i)) :
    multiProdState v =
      ofBipartiteState (ιA := ιA) (ιB := ιB)
        (prodState (v 0 : EuclideanSpace ℂ ιA) (v 1 : EuclideanSpace ℂ ιB)) := by
  ext f
  rw [multiProdState_apply, Fin.prod_univ_two, ofBipartiteState_apply, prodState_apply]

/-- Bessel's inequality for a finite orthonormal family: `∑ j, ‖⟪x j, a⟫‖² ≤ ‖a‖²`. -/
theorem sum_norm_inner_sq_le_of_orthonormal {ι κ : Type*} [Fintype ι] [Fintype κ]
    {x : κ → EuclideanSpace ℂ ι} (hx : Orthonormal ℂ x) (a : EuclideanSpace ℂ ι) :
    ∑ j : κ, ‖inner ℂ (x j) a‖ ^ 2 ≤ ‖a‖ ^ 2 := by
  classical
  let p : EuclideanSpace ℂ ι := ∑ j : κ, inner ℂ (x j) a • x j
  have hxx : ∀ j l : κ, inner ℂ (x j) (x l) = if j = l then 1 else 0 := orthonormal_iff_ite.mp hx
  have hpp : inner ℂ p p = ∑ j : κ, star (inner ℂ (x j) a) * inner ℂ (x j) a := by
    simp only [p, sum_inner, inner_sum, inner_smul_left, inner_smul_right, Complex.star_def]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_eq_single j]
    · rw [hxx j j, ite_eq_left rfl, mul_one, mul_comm]
    · intro l _ hlj
      rw [hxx l j, ite_eq_right hlj, mul_zero]
    · intro h; exact (h (mem_univ _)).elim
  have horth : inner ℂ p (a - p) = 0 := by
    rw [inner_sub_right]
    have h1 : inner ℂ p a = ∑ j : κ, star (inner ℂ (x j) a) * inner ℂ (x j) a := by
      simp only [p, sum_inner, inner_smul_left, Complex.star_def]
    rw [h1, hpp, sub_self]
  have hp_norm : ‖p‖ ^ 2 = ∑ j : κ, ‖inner ℂ (x j) a‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow, Complex.ofReal_sum]
    have hself : ((‖p‖ : ℂ) ^ 2) = inner ℂ p p := by
      simpa only [Complex.coe_algebraMap] using (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) p).symm
    rw [hself, hpp]
    refine sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero p (a - p) horth
  rw [add_sub_cancel, ← sq, ← sq, ← sq] at hpyth
  linarith [sq_nonneg ‖a - p‖]

/-- **Lemma (`lem:bipartite`, part 1 — Bipartite overlap)**: if a bipartite pure state has
Schmidt decomposition `|ψ⟩ = ∑ j, √(λ_j) |x_j⟩|y_j⟩` (`λ_j > 0`, `∑ λ_j = 1`), then
`Overlap_2(|ψ⟩) = max_j λ_j`. -/
theorem bipartite_overlap_eq_max.{u, v} {ιA ιB : Type u} {κ : Type v}
    [Fintype ιA] [Fintype ιB] [Fintype κ]
    {ψ : EuclideanSpace ℂ (ιA × ιB)} {lam : κ → ℝ}
    {x : κ → EuclideanSpace ℂ ιA} {y : κ → EuclideanSpace ℂ ιB}
    (hx : Orthonormal ℂ x) (hy : Orthonormal ℂ y)
    (hlam_pos : ∀ j, 0 < lam j) (hlam_sum : ∑ j, lam j = 1)
    (hψ : ψ = ∑ j : κ, ((Real.sqrt (lam j) : ℝ) : ℂ) • prodState (x j) (y j)) :
    ∃ j₀ : κ, lam j₀ = productOverlap (ofBipartiteState ψ) ∧ ∀ j : κ, lam j ≤ lam j₀ := by
  classical
  have hκ_ne : (univ : Finset κ).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    rw [hemp, sum_empty] at hlam_sum
    norm_num at hlam_sum
  obtain ⟨j₀, _, hj₀_max⟩ := exists_max_image univ lam hκ_ne
  refine ⟨j₀, ?_, fun j => hj₀_max j (mem_univ j)⟩
  have hj₀_pos : 0 < lam j₀ := hlam_pos j₀
  have hxx : ∀ j l : κ, inner ℂ (x j) (x l) = if j = l then 1 else 0 := orthonormal_iff_ite.mp hx
  have hyy : ∀ j l : κ, inner ℂ (y j) (y l) = if j = l then 1 else 0 := orthonormal_iff_ite.mp hy
  apply le_antisymm
  · let v : ∀ i : Fin 2, EuclideanSpace ℂ (bipartiteFamily ιA ιB i) :=
      fun i => match i with | ⟨0, _⟩ => x j₀ | ⟨1, _⟩ => y j₀
    have hv : ∀ i : Fin 2, ‖v i‖ = 1 := fun i => by
      fin_cases i
      · exact hx.1 j₀
      · exact hy.1 j₀
    have hle := norm_inner_multiProdState_sq_le_productOverlap (ofBipartiteState ψ) hv
    conv_lhs at hle => rw [multiProdState_two_eq, inner_ofBipartiteState, hψ, sum_inner]
    have hinner :
        ∑ j : κ, inner ℂ (((Real.sqrt (lam j) : ℝ) : ℂ) • prodState (x j) (y j))
            (prodState (x j₀) (y j₀)) = ((Real.sqrt (lam j₀) : ℝ) : ℂ) := by
      rw [sum_eq_single j₀]
      · rw [inner_smul_left, inner_prodState, hxx j₀ j₀, hyy j₀ j₀, ite_eq_left rfl,
          Complex.conj_ofReal, mul_one, mul_one]
      · intro j _ hj
        rw [inner_smul_left, inner_prodState, hxx j j₀, ite_eq_right hj, zero_mul, mul_zero]
      · intro h; exact (h (mem_univ _)).elim
    rw [hinner] at hle
    have hnorm : ‖((Real.sqrt (lam j₀) : ℝ) : ℂ)‖ ^ 2 = lam j₀ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hj₀_pos.le]
    rwa [hnorm] at hle
  · refine productOverlap_le_of_forall ?_ ?_
    · let v : ∀ i : Fin 2, EuclideanSpace ℂ (bipartiteFamily ιA ιB i) :=
        fun i => match i with | ⟨0, _⟩ => x j₀ | ⟨1, _⟩ => y j₀
      have hv : ∀ i : Fin 2, ‖v i‖ = 1 := fun i => by
        fin_cases i
        · exact hx.1 j₀
        · exact hy.1 j₀
      exact ⟨v, hv⟩
    · intro v hv
      rw [multiProdState_two_eq, inner_ofBipartiteState, hψ, sum_inner]
      have htri :
          ‖∑ j : κ, inner ℂ (((Real.sqrt (lam j) : ℝ) : ℂ) • prodState (x j) (y j))
              (prodState (v 0) (v 1))‖ ≤
          Real.sqrt (lam j₀) *
            (Real.sqrt (∑ j : κ, ‖inner ℂ (x j) (v 0)‖ ^ 2) *
              Real.sqrt (∑ j : κ, ‖inner ℂ (y j) (v 1)‖ ^ 2)) := by
        calc
          ‖∑ j : κ, inner ℂ (((Real.sqrt (lam j) : ℝ) : ℂ) • prodState (x j) (y j))
              (prodState (v 0) (v 1))‖
            ≤ ∑ j : κ, ‖inner ℂ (((Real.sqrt (lam j) : ℝ) : ℂ) • prodState (x j) (y j))
                (prodState (v 0) (v 1))‖ := norm_sum_le _ _
          _ = ∑ j : κ, Real.sqrt (lam j) * (‖inner ℂ (x j) (v 0)‖ * ‖inner ℂ (y j) (v 1)‖) := by
              refine sum_congr rfl fun j _ => ?_
              rw [inner_smul_left, inner_prodState, norm_mul, norm_mul, Complex.conj_ofReal,
                Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          _ ≤ ∑ j : κ, Real.sqrt (lam j₀) * (‖inner ℂ (x j) (v 0)‖ * ‖inner ℂ (y j) (v 1)‖) := by
              refine sum_le_sum fun j _ => ?_
              exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hj₀_max j (mem_univ j)))
                (by positivity)
          _ = Real.sqrt (lam j₀) * ∑ j : κ, ‖inner ℂ (x j) (v 0)‖ * ‖inner ℂ (y j) (v 1)‖ :=
              (mul_sum ..).symm
          _ ≤ Real.sqrt (lam j₀) *
                (Real.sqrt (∑ j : κ, ‖inner ℂ (x j) (v 0)‖ ^ 2) *
                  Real.sqrt (∑ j : κ, ‖inner ℂ (y j) (v 1)‖ ^ 2)) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
              exact Real.sum_mul_le_sqrt_mul_sqrt univ
                (fun j => ‖inner ℂ (x j) (v 0)‖) (fun j => ‖inner ℂ (y j) (v 1)‖)
      have hbA : Real.sqrt (∑ j : κ, ‖inner ℂ (x j) (v 0)‖ ^ 2) ≤ 1 := by
        have h := sum_norm_inner_sq_le_of_orthonormal hx (v 0)
        have hv0 : ‖(v 0 : EuclideanSpace ℂ ιA)‖ = 1 := hv 0
        rw [hv0, one_pow] at h
        exact Real.sqrt_le_one.mpr h
      have hbB : Real.sqrt (∑ j : κ, ‖inner ℂ (y j) (v 1)‖ ^ 2) ≤ 1 := by
        have h := sum_norm_inner_sq_le_of_orthonormal hy (v 1)
        have hv1 : ‖(v 1 : EuclideanSpace ℂ ιB)‖ = 1 := hv 1
        rw [hv1, one_pow] at h
        exact Real.sqrt_le_one.mpr h
      have hbound :
          ‖∑ j : κ, inner ℂ (((Real.sqrt (lam j) : ℝ) : ℂ) • prodState (x j) (y j))
              (prodState (v 0) (v 1))‖ ≤ Real.sqrt (lam j₀) := by
        calc
          _ ≤ Real.sqrt (lam j₀) *
                (Real.sqrt (∑ j : κ, ‖inner ℂ (x j) (v 0)‖ ^ 2) *
                  Real.sqrt (∑ j : κ, ‖inner ℂ (y j) (v 1)‖ ^ 2)) := htri
          _ ≤ Real.sqrt (lam j₀) * (1 * 1) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
              exact mul_le_mul hbA hbB (Real.sqrt_nonneg _) zero_le_one
          _ = Real.sqrt (lam j₀) := by ring
      have hsq := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hbound
      rwa [Real.sq_sqrt hj₀_pos.le] at hsq

/-- **Lemma (`lem:bipartite`, part 2 — Bipartite acceptance)**: if a bipartite pure state has
Schmidt decomposition `|ψ⟩ = ∑ j, √(λ_j) |x_j⟩|y_j⟩` (`λ_j > 0`, `∑ λ_j = 1`), then
`PT_2(|ψ⟩) = (1 + ∑ j, λ_j²) / 2`. -/
theorem bipartite_productTestProb_eq.{u, v} {ιA ιB : Type u} {κ : Type v}
    [Fintype ιA] [Fintype ιB] [Fintype κ]
    {ψ : EuclideanSpace ℂ (ιA × ιB)} {lam : κ → ℝ}
    {x : κ → EuclideanSpace ℂ ιA} {y : κ → EuclideanSpace ℂ ιB}
    (hx : Orthonormal ℂ x) (hy : Orthonormal ℂ y)
    (hlam_pos : ∀ j, 0 < lam j) (hlam_sum : ∑ j, lam j = 1)
    (hψ : ψ = ∑ j : κ, ((Real.sqrt (lam j) : ℝ) : ℂ) • prodState (x j) (y j)) :
    productTestProb (ofBipartiteState ψ) = (1 + ∑ j : κ, lam j ^ 2) / 2 := by
  classical
  have hxx : ∀ j l : κ, inner ℂ (x j) (x l) = if j = l then 1 else 0 := orthonormal_iff_ite.mp hx
  have hyy : ∀ j l : κ, inner ℂ (y j) (y l) = if j = l then 1 else 0 := orthonormal_iff_ite.mp hy
  have hnorm_ψ : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      apply Complex.ofReal_injective
      have hself : ((‖ψ‖ ^ 2 : ℝ) : ℂ) = inner ℂ ψ ψ := by
        rw [Complex.ofReal_pow]
        simpa only [Complex.coe_algebraMap] using (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ψ).symm
      rw [hself, hψ, sum_inner]
      have hinner :
          ∑ j : κ, inner ℂ (((Real.sqrt (lam j) : ℝ) : ℂ) • prodState (x j) (y j))
            (∑ l : κ, ((Real.sqrt (lam l) : ℝ) : ℂ) • prodState (x l) (y l)) =
          ∑ j : κ, ((lam j : ℝ) : ℂ) := by
        refine sum_congr rfl fun j _ => ?_
        rw [inner_sum, sum_eq_single j]
        · rw [inner_smul_left, inner_smul_right, inner_prodState, hxx j j, hyy j j,
            ite_eq_left rfl, Complex.conj_ofReal, mul_one, mul_one, ← Complex.ofReal_mul,
            Real.mul_self_sqrt (hlam_pos j).le]
        · intro l _ hlj
          rw [inner_smul_left, inner_smul_right, inner_prodState, hxx j l, ite_eq_right hlj.symm,
            zero_mul, mul_zero, mul_zero]
        · intro h; exact (h (mem_univ _)).elim
      rw [hinner, ← Complex.ofReal_sum, hlam_sum]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg ψ])
  have hnorm_b : ‖ofBipartiteState ψ‖ = 1 := by rw [norm_ofBipartiteState, hnorm_ψ]
  rw [productTestProb_eq_sum_purity]
  have hsets : (univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by
    ext S
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
    · right; left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
    · left; ext i; fin_cases i <;> simp [h0, h1]
  rw [hsets, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  have h_empty : (reducedDensityMatrix (∅ : Finset (Fin 2)) (ofBipartiteState ψ) *
      reducedDensityMatrix ∅ (ofBipartiteState ψ)).trace.re = 1 := by
    rw [trace_sq_reducedDensityMatrix_empty hnorm_b, Complex.one_re]
  have h_full : (reducedDensityMatrix ({0, 1} : Finset (Fin 2)) (ofBipartiteState ψ) *
      reducedDensityMatrix {0, 1} (ofBipartiteState ψ)).trace.re = 1 := by
    have htr : (reducedDensityMatrix ({0, 1} : Finset (Fin 2)) (ofBipartiteState ψ) *
        reducedDensityMatrix {0, 1} (ofBipartiteState ψ)).trace = 1 := by
      let S : Finset (Fin 2) := {0, 1}
      have hS_univ : S = univ := by ext i; fin_cases i <;> simp [S]
      have hSc : (Sᶜ : Finset (Fin 2)) = ∅ := by rw [hS_univ, compl_univ]
      let e : (∀ i : S, bipartiteFamily ιA ιB i) ≃ (∀ i : Fin 2, bipartiteFamily ιA ιB i) :=
        { toFun := fun u i => u ⟨i, by rw [hS_univ]; exact mem_univ i⟩
          invFun := fun x i => x i.1
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hρ : reducedDensityMatrix S (ofBipartiteState ψ) =
          (pureState (ofBipartiteState ψ)).submatrix e e := by
        ext u v
        rw [reducedDensityMatrix_apply]
        let w₀ : ∀ i : (Sᶜ : Finset (Fin 2)), bipartiteFamily ιA ιB i :=
          fun ⟨i, hi⟩ => (by rw [hSc] at hi; exact (notMem_empty i hi).elim)
        have huniq :
            (univ : Finset (∀ i : (Sᶜ : Finset (Fin 2)), bipartiteFamily ιA ιB i)) = {w₀} := by
          ext w
          simp only [mem_univ, mem_singleton, true_iff]
          funext ⟨i, hi⟩
          rw [hSc] at hi
          exact (notMem_empty i hi).elim
        rw [huniq, sum_singleton]
        have heq (z : ∀ i : S, bipartiteFamily ιA ιB i) :
            (splitSubsetEquiv S).symm (z, w₀) = e z := by
          funext i
          have hi : i ∈ S := by rw [hS_univ]; exact mem_univ i
          rw [splitSubsetEquiv_symm_apply, dite_eq_left hi]
          rfl
        rw [heq u, heq v]
        simp only [Matrix.submatrix_apply, pureState_apply]
      have hsq : reducedDensityMatrix S (ofBipartiteState ψ) *
          reducedDensityMatrix S (ofBipartiteState ψ) =
          reducedDensityMatrix S (ofBipartiteState ψ) := by
        rw [hρ]
        ext u v
        simp only [Matrix.mul_apply, Matrix.submatrix_apply]
        have hmul : ∑ z, (pureState (ofBipartiteState ψ)) (e u) (e z) *
            (pureState (ofBipartiteState ψ)) (e z) (e v) =
            (pureState (ofBipartiteState ψ) * pureState (ofBipartiteState ψ)) (e u) (e v) :=
          Fintype.sum_equiv e _ _ fun _ => rfl
        rw [hmul, pureState_mul_self_of_norm_eq_one _ hnorm_b]
      rw [hsq, (isDensityMatrix_reducedDensityMatrix S hnorm_b).trace_eq_one]
    rw [htr, Complex.one_re]
  -- Helper: compute `Tr((∑_j λ_j |z_j⟩⟨z_j|)²)` for an orthonormal family `z`.
  have htrace_gram {ιZ : Type u} [Fintype ιZ] {z : κ → EuclideanSpace ℂ ιZ} (hz : Orthonormal ℂ z) :
      (∑ a₁ : ιZ, ∑ a₂ : ιZ,
        (∑ j : κ, ((lam j : ℝ) : ℂ) * ((z j).ofLp a₁ * star ((z j).ofLp a₂))) *
        (∑ l : κ, ((lam l : ℝ) : ℂ) * ((z l).ofLp a₂ * star ((z l).ofLp a₁)))).re =
      ∑ j : κ, lam j ^ 2 := by
    have hzz : ∀ j l : κ, inner ℂ (z j) (z l) = if j = l then 1 else 0 := orthonormal_iff_ite.mp hz
    have htr :
        ∑ a₁ : ιZ, ∑ a₂ : ιZ,
          (∑ j : κ, ((lam j : ℝ) : ℂ) * ((z j).ofLp a₁ * star ((z j).ofLp a₂))) *
          (∑ l : κ, ((lam l : ℝ) : ℂ) * ((z l).ofLp a₂ * star ((z l).ofLp a₁))) =
        ∑ j : κ, ((lam j ^ 2 : ℝ) : ℂ) := by
      calc
        ∑ a₁ : ιZ, ∑ a₂ : ιZ,
            (∑ j : κ, ((lam j : ℝ) : ℂ) * ((z j).ofLp a₁ * star ((z j).ofLp a₂))) *
            (∑ l : κ, ((lam l : ℝ) : ℂ) * ((z l).ofLp a₂ * star ((z l).ofLp a₁)))
          = ∑ a₁ : ιZ, ∑ a₂ : ιZ, ∑ j : κ, ∑ l : κ,
              ((lam j : ℝ) : ℂ) * ((z j).ofLp a₁ * star ((z j).ofLp a₂)) *
                (((lam l : ℝ) : ℂ) * ((z l).ofLp a₂ * star ((z l).ofLp a₁))) := by
            refine sum_congr rfl fun a₁ _ => sum_congr rfl fun a₂ _ => ?_
            rw [sum_mul]
            refine sum_congr rfl fun j _ => mul_sum ..
        _ = ∑ j : κ, ∑ l : κ, ∑ a₁ : ιZ, ∑ a₂ : ιZ,
              ((lam j : ℝ) : ℂ) * ((z j).ofLp a₁ * star ((z j).ofLp a₂)) *
                (((lam l : ℝ) : ℂ) * ((z l).ofLp a₂ * star ((z l).ofLp a₁))) := by
            trans ∑ a₁ : ιZ, ∑ j : κ, ∑ l : κ, ∑ a₂ : ιZ,
                ((lam j : ℝ) : ℂ) * ((z j).ofLp a₁ * star ((z j).ofLp a₂)) *
                  (((lam l : ℝ) : ℂ) * ((z l).ofLp a₂ * star ((z l).ofLp a₁)))
            · refine sum_congr rfl fun a₁ _ => ?_
              rw [sum_comm]
              refine sum_congr rfl fun j _ => sum_comm
            rw [sum_comm]
            refine sum_congr rfl fun j _ => sum_comm
        _ = ∑ j : κ, ∑ l : κ, ((lam j : ℝ) : ℂ) * ((lam l : ℝ) : ℂ) *
              (∑ a₁ : ιZ, (z j).ofLp a₁ * star ((z l).ofLp a₁)) *
              (∑ a₂ : ιZ, (z l).ofLp a₂ * star ((z j).ofLp a₂)) := by
            refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
            calc
              ∑ a₁ : ιZ, ∑ a₂ : ιZ,
                  ((lam j : ℝ) : ℂ) * ((z j).ofLp a₁ * star ((z j).ofLp a₂)) *
                    (((lam l : ℝ) : ℂ) * ((z l).ofLp a₂ * star ((z l).ofLp a₁)))
                = ∑ a₁ : ιZ, ∑ a₂ : ιZ,
                    (((lam j : ℝ) : ℂ) * ((lam l : ℝ) : ℂ) *
                      ((z j).ofLp a₁ * star ((z l).ofLp a₁))) *
                    ((z l).ofLp a₂ * star ((z j).ofLp a₂)) := by
                  refine sum_congr rfl fun a₁ _ => sum_congr rfl fun a₂ _ => by ring
              _ = ∑ a₁ : ιZ,
                    (((lam j : ℝ) : ℂ) * ((lam l : ℝ) : ℂ) *
                      ((z j).ofLp a₁ * star ((z l).ofLp a₁))) *
                    (∑ a₂ : ιZ, (z l).ofLp a₂ * star ((z j).ofLp a₂)) := by
                  refine sum_congr rfl fun a₁ _ => (mul_sum ..).symm
              _ = ((lam j : ℝ) : ℂ) * ((lam l : ℝ) : ℂ) *
                    (∑ a₁ : ιZ, (z j).ofLp a₁ * star ((z l).ofLp a₁)) *
                    (∑ a₂ : ιZ, (z l).ofLp a₂ * star ((z j).ofLp a₂)) := by
                  rw [← sum_mul, ← mul_sum]
        _ = ∑ j : κ, ((lam j ^ 2 : ℝ) : ℂ) := by
            refine sum_congr rfl fun j _ => ?_
            rw [sum_eq_single j]
            · have h1 : ∑ a₁ : ιZ, (z j).ofLp a₁ * star ((z j).ofLp a₁) = 1 := by
                have h := hzz j j
                simpa only [↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
                  Pi.star_apply] using h
              rw [h1, mul_one, mul_one, ← Complex.ofReal_mul, sq]
            · intro l _ hlj
              have h0 : ∑ a₁ : ιZ, (z j).ofLp a₁ * star ((z l).ofLp a₁) = 0 := by
                have h := hzz l j
                rw [ite_eq_right hlj] at h
                simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
                  Pi.star_apply] using h
              rw [h0, mul_zero, zero_mul]
            · intro h; exact (h (mem_univ _)).elim
    rw [htr, Complex.re_sum]
    refine sum_congr rfl fun j _ => Complex.ofReal_re _
  have hρA_entry (u v : ∀ i : ({0} : Finset (Fin 2)), bipartiteFamily ιA ιB i) :
      reducedDensityMatrix ({0} : Finset (Fin 2)) (ofBipartiteState ψ) u v =
        ∑ j : κ, ((lam j : ℝ) : ℂ) * ((x j).ofLp (u ⟨0, by simp⟩) *
          star ((x j).ofLp (v ⟨0, by simp⟩))) := by
    let eB : (∀ i : (({0} : Finset (Fin 2))ᶜ : Finset (Fin 2)), bipartiteFamily ιA ιB i) ≃ ιB :=
      { toFun := fun w => w ⟨1, by decide⟩
        invFun := fun b ⟨i, hi⟩ => by
          have hi1 : i = 1 := by fin_cases i <;> simp at hi ⊢
          subst hi1
          exact b
        left_inv := fun w => by
          funext ⟨i, hi⟩
          have hi1 : i = 1 := by fin_cases i <;> simp at hi ⊢
          subst hi1
          rfl
        right_inv := fun _ => rfl }
    rw [reducedDensityMatrix_apply]
    refine (Fintype.sum_equiv eB _ (fun b : ιB =>
        ψ.ofLp (u ⟨0, by simp⟩, b) * star (ψ.ofLp (v ⟨0, by simp⟩, b))) fun w => ?_).trans ?_
    · rw [ofBipartiteState_apply, ofBipartiteState_apply, splitSubsetEquiv_symm_apply,
        splitSubsetEquiv_symm_apply, splitSubsetEquiv_symm_apply, splitSubsetEquiv_symm_apply]
      have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by simp
      have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
      simp [h0, h1, eB]
    · simp only [hψ, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, prodState_apply, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
      simp_rw [sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_comm, sum_eq_single j]
      · have hnorm_y : ∑ b : ιB, (y j).ofLp b * (starRingEnd ℂ) ((y j).ofLp b) = 1 := by
          have h := hyy j j
          simpa only [↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
            Pi.star_apply, Complex.star_def] using h
        have hsq : ((Real.sqrt (lam j) : ℝ) : ℂ) * ((Real.sqrt (lam j) : ℝ) : ℂ) =
            ((lam j : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam_pos j).le]
        calc
          ∑ b : ιB,
              ((Real.sqrt (lam j) : ℝ) : ℂ) * ((x j).ofLp (u ⟨0, by simp⟩) * (y j).ofLp b) *
                (((Real.sqrt (lam j) : ℝ) : ℂ) *
                  ((starRingEnd ℂ) ((x j).ofLp (v ⟨0, by simp⟩)) *
                    (starRingEnd ℂ) ((y j).ofLp b)))
            = ((Real.sqrt (lam j) : ℝ) : ℂ) * ((Real.sqrt (lam j) : ℝ) : ℂ) *
                ((x j).ofLp (u ⟨0, by simp⟩) * (starRingEnd ℂ) ((x j).ofLp (v ⟨0, by simp⟩))) *
                ∑ b : ιB, (y j).ofLp b * (starRingEnd ℂ) ((y j).ofLp b) := by
              rw [mul_sum]
              refine sum_congr rfl fun b _ => by ring
          _ = ((lam j : ℝ) : ℂ) *
                ((x j).ofLp (u ⟨0, by simp⟩) * (starRingEnd ℂ) ((x j).ofLp (v ⟨0, by simp⟩))) := by
              rw [hsq, hnorm_y, mul_one]
      · intro l _ hlj
        have horth_y : ∑ b : ιB, (y j).ofLp b * (starRingEnd ℂ) ((y l).ofLp b) = 0 := by
          have h := hyy l j
          rw [ite_eq_right hlj] at h
          simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
            Pi.star_apply, Complex.star_def] using h
        calc
          ∑ b : ιB,
              ((Real.sqrt (lam j) : ℝ) : ℂ) * ((x j).ofLp (u ⟨0, by simp⟩) * (y j).ofLp b) *
                (((Real.sqrt (lam l) : ℝ) : ℂ) *
                  ((starRingEnd ℂ) ((x l).ofLp (v ⟨0, by simp⟩)) *
                    (starRingEnd ℂ) ((y l).ofLp b)))
            = ((Real.sqrt (lam j) : ℝ) : ℂ) * ((Real.sqrt (lam l) : ℝ) : ℂ) *
                ((x j).ofLp (u ⟨0, by simp⟩) * (starRingEnd ℂ) ((x l).ofLp (v ⟨0, by simp⟩))) *
                ∑ b : ιB, (y j).ofLp b * (starRingEnd ℂ) ((y l).ofLp b) := by
              rw [mul_sum]
              refine sum_congr rfl fun b _ => by ring
          _ = 0 := by rw [horth_y, mul_zero]
      · intro h; exact (h (mem_univ _)).elim
  have h_0 : (reducedDensityMatrix ({0} : Finset (Fin 2)) (ofBipartiteState ψ) *
      reducedDensityMatrix {0} (ofBipartiteState ψ)).trace.re = ∑ j : κ, lam j ^ 2 := by
    let eA : (∀ i : ({0} : Finset (Fin 2)), bipartiteFamily ιA ιB i) ≃ ιA :=
      { toFun := fun u => u ⟨0, by simp⟩
        invFun := fun a ⟨i, hi⟩ => by
          have hi0 : i = 0 := by fin_cases i <;> simp at hi ⊢
          subst hi0
          exact a
        left_inv := fun u => by
          funext ⟨i, hi⟩
          have hi0 : i = 0 := by fin_cases i <;> simp at hi ⊢
          subst hi0
          rfl
        right_inv := fun _ => rfl }
    rw [Matrix.trace]
    simp only [diag_apply, Matrix.mul_apply, hρA_entry]
    have hreidx :
        ∑ u : ∀ i : ({0} : Finset (Fin 2)), bipartiteFamily ιA ιB i,
          ∑ v : ∀ i : ({0} : Finset (Fin 2)), bipartiteFamily ιA ιB i,
            (∑ j : κ, ((lam j : ℝ) : ℂ) *
              ((x j).ofLp (u ⟨0, by simp⟩) * star ((x j).ofLp (v ⟨0, by simp⟩)))) *
            (∑ l : κ, ((lam l : ℝ) : ℂ) *
              ((x l).ofLp (v ⟨0, by simp⟩) * star ((x l).ofLp (u ⟨0, by simp⟩)))) =
        ∑ a₁ : ιA, ∑ a₂ : ιA,
          (∑ j : κ, ((lam j : ℝ) : ℂ) * ((x j).ofLp a₁ * star ((x j).ofLp a₂))) *
          (∑ l : κ, ((lam l : ℝ) : ℂ) * ((x l).ofLp a₂ * star ((x l).ofLp a₁))) :=
      Fintype.sum_equiv eA _ _ fun _ => Fintype.sum_equiv eA _ _ fun _ => rfl
    rw [hreidx]
    exact htrace_gram hx
  have hρB_entry (u v : ∀ i : ({1} : Finset (Fin 2)), bipartiteFamily ιA ιB i) :
      reducedDensityMatrix ({1} : Finset (Fin 2)) (ofBipartiteState ψ) u v =
        ∑ j : κ, ((lam j : ℝ) : ℂ) * ((y j).ofLp (u ⟨1, by simp⟩) *
          star ((y j).ofLp (v ⟨1, by simp⟩))) := by
    let eA : (∀ i : (({1} : Finset (Fin 2))ᶜ : Finset (Fin 2)), bipartiteFamily ιA ιB i) ≃ ιA :=
      { toFun := fun w => w ⟨0, by decide⟩
        invFun := fun a ⟨i, hi⟩ => by
          have hi0 : i = 0 := by fin_cases i <;> simp at hi ⊢
          subst hi0
          exact a
        left_inv := fun w => by
          funext ⟨i, hi⟩
          have hi0 : i = 0 := by fin_cases i <;> simp at hi ⊢
          subst hi0
          rfl
        right_inv := fun _ => rfl }
    rw [reducedDensityMatrix_apply]
    refine (Fintype.sum_equiv eA _ (fun a : ιA =>
        ψ.ofLp (a, u ⟨1, by simp⟩) * star (ψ.ofLp (a, v ⟨1, by simp⟩))) fun w => ?_).trans ?_
    · rw [ofBipartiteState_apply, ofBipartiteState_apply, splitSubsetEquiv_symm_apply,
        splitSubsetEquiv_symm_apply, splitSubsetEquiv_symm_apply, splitSubsetEquiv_symm_apply]
      have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
      have h1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by simp
      simp [h0, h1, eA]
    · simp only [hψ, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, prodState_apply, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
      simp_rw [sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_comm, sum_eq_single j]
      · have hnorm_x : ∑ a : ιA, (x j).ofLp a * (starRingEnd ℂ) ((x j).ofLp a) = 1 := by
          have h := hxx j j
          simpa only [↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
            Pi.star_apply, Complex.star_def] using h
        have hsq : ((Real.sqrt (lam j) : ℝ) : ℂ) * ((Real.sqrt (lam j) : ℝ) : ℂ) =
            ((lam j : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam_pos j).le]
        calc
          ∑ a : ιA,
              ((Real.sqrt (lam j) : ℝ) : ℂ) * ((x j).ofLp a * (y j).ofLp (u ⟨1, by simp⟩)) *
                (((Real.sqrt (lam j) : ℝ) : ℂ) *
                  ((starRingEnd ℂ) ((x j).ofLp a) *
                    (starRingEnd ℂ) ((y j).ofLp (v ⟨1, by simp⟩))))
            = ((Real.sqrt (lam j) : ℝ) : ℂ) * ((Real.sqrt (lam j) : ℝ) : ℂ) *
                ((y j).ofLp (u ⟨1, by simp⟩) * (starRingEnd ℂ) ((y j).ofLp (v ⟨1, by simp⟩))) *
                ∑ a : ιA, (x j).ofLp a * (starRingEnd ℂ) ((x j).ofLp a) := by
              rw [mul_sum]
              refine sum_congr rfl fun a _ => by ring
          _ = ((lam j : ℝ) : ℂ) *
                ((y j).ofLp (u ⟨1, by simp⟩) * (starRingEnd ℂ) ((y j).ofLp (v ⟨1, by simp⟩))) := by
              rw [hsq, hnorm_x, mul_one]
      · intro l _ hlj
        have horth_x : ∑ a : ιA, (x j).ofLp a * (starRingEnd ℂ) ((x l).ofLp a) = 0 := by
          have h := hxx l j
          rw [ite_eq_right hlj] at h
          simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
            Pi.star_apply, Complex.star_def] using h
        calc
          ∑ a : ιA,
              ((Real.sqrt (lam j) : ℝ) : ℂ) * ((x j).ofLp a * (y j).ofLp (u ⟨1, by simp⟩)) *
                (((Real.sqrt (lam l) : ℝ) : ℂ) *
                  ((starRingEnd ℂ) ((x l).ofLp a) *
                    (starRingEnd ℂ) ((y l).ofLp (v ⟨1, by simp⟩))))
            = ((Real.sqrt (lam j) : ℝ) : ℂ) * ((Real.sqrt (lam l) : ℝ) : ℂ) *
                ((y j).ofLp (u ⟨1, by simp⟩) * (starRingEnd ℂ) ((y l).ofLp (v ⟨1, by simp⟩))) *
                ∑ a : ιA, (x j).ofLp a * (starRingEnd ℂ) ((x l).ofLp a) := by
              rw [mul_sum]
              refine sum_congr rfl fun a _ => by ring
          _ = 0 := by rw [horth_x, mul_zero]
      · intro h; exact (h (mem_univ _)).elim
  have h_1 : (reducedDensityMatrix ({1} : Finset (Fin 2)) (ofBipartiteState ψ) *
      reducedDensityMatrix {1} (ofBipartiteState ψ)).trace.re = ∑ j : κ, lam j ^ 2 := by
    let eB : (∀ i : ({1} : Finset (Fin 2)), bipartiteFamily ιA ιB i) ≃ ιB :=
      { toFun := fun u => u ⟨1, by simp⟩
        invFun := fun b ⟨i, hi⟩ => by
          have hi1 : i = 1 := by fin_cases i <;> simp at hi ⊢
          subst hi1
          exact b
        left_inv := fun u => by
          funext ⟨i, hi⟩
          have hi1 : i = 1 := by fin_cases i <;> simp at hi ⊢
          subst hi1
          rfl
        right_inv := fun _ => rfl }
    rw [Matrix.trace]
    simp only [diag_apply, Matrix.mul_apply, hρB_entry]
    have hreidx :
        ∑ u : ∀ i : ({1} : Finset (Fin 2)), bipartiteFamily ιA ιB i,
          ∑ v : ∀ i : ({1} : Finset (Fin 2)), bipartiteFamily ιA ιB i,
            (∑ j : κ, ((lam j : ℝ) : ℂ) *
              ((y j).ofLp (u ⟨1, by simp⟩) * star ((y j).ofLp (v ⟨1, by simp⟩)))) *
            (∑ l : κ, ((lam l : ℝ) : ℂ) *
              ((y l).ofLp (v ⟨1, by simp⟩) * star ((y l).ofLp (u ⟨1, by simp⟩)))) =
        ∑ b₁ : ιB, ∑ b₂ : ιB,
          (∑ j : κ, ((lam j : ℝ) : ℂ) * ((y j).ofLp b₁ * star ((y j).ofLp b₂))) *
          (∑ l : κ, ((lam l : ℝ) : ℂ) * ((y l).ofLp b₂ * star ((y l).ofLp b₁))) :=
      Fintype.sum_equiv eB _ _ fun _ => Fintype.sum_equiv eB _ _ fun _ => rfl
    rw [hreidx]
    exact htrace_gram hy
  rw [h_empty, h_0, h_1, h_full]
  ring

end Papers.arxiv_2607_21477

end
