module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengzuo Zhuge, Zheng Jiang, Zhefan Xu, Wei
   Chen, "Revealing dynamics of non-autonomous complex systems from data", arXiv:2605.13878
   (v1), https://arxiv.org/abs/2605.13878. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2605_13878.BasisLibrary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algebraic Independence and Equivalence Theorem for Basis Functions

Equivalence Theorem for Basis Functions (`arXiv:2605.13878v1`, Section "Equivalence theorem for
basis functions", `3paper.tex:228-233`, Equations (4)--(8)) and a compiling counterexample when
$\Delta\nu = 0$.

## Main definitions and results

* `Papers.«arxiv-2605.13878».IsAlgIndepUpToDegree`: algebraic independence of the state sub-basis
  functions `g_0, ..., g_{z-1}` up to total degree `k`.
* `Papers.«arxiv-2605.13878».equivalence_theorem_basis_functions`: equality of spans, equality of
  column spaces, and exact dimension $\binom{z + 1 + k}{k}$ (`3paper.tex:228-233`).
* `Papers.«arxiv-2605.13878».counterexample_zero_delta_nu`: counterexample when $\Delta\nu = 0$.
-/

public section

namespace Papers.arxiv_2605_13878

open scoped Matrix

/-! ### Algebraic independence and Equivalence Theorem for Basis Functions -/

/-- State sub-basis functions `g_0, ..., g_{z-1}` are algebraically independent up to total
degree `k` if polynomial evaluation on `MvPolynomial.restrictTotalDegree (Fin z) ℝ k` is
injective (`3paper.tex:197`). -/
def IsAlgIndepUpToDegree {d z : ℕ} (g : Fin z → (Fin d → ℝ) → ℝ) (k : ℕ) : Prop :=
  Function.Injective fun p : MvPolynomial.restrictTotalDegree (Fin z) ℝ k =>
    fun x : Fin d → ℝ => MvPolynomial.eval (fun r => g r x) p.1

theorem isAlgIndepUpToDegree_def {d z : ℕ} (g : Fin z → (Fin d → ℝ) → ℝ) (k : ℕ) :
    IsAlgIndepUpToDegree g k =
      Function.Injective fun p : MvPolynomial.restrictTotalDegree (Fin z) ℝ k =>
        fun x : Fin d → ℝ => MvPolynomial.eval (fun r => g r x) p.1 := by
  unfold IsAlgIndepUpToDegree
  rfl

@[simp]
theorem isAlgIndepUpToDegree_iff {d z : ℕ} {g : Fin z → (Fin d → ℝ) → ℝ} {k : ℕ} :
    IsAlgIndepUpToDegree g k ↔
      Function.Injective fun p : MvPolynomial.restrictTotalDegree (Fin z) ℝ k =>
        fun x : Fin d → ℝ => MvPolynomial.eval (fun r => g r x) p.1 :=
  Iff.rfl

private noncomputable def sliceLast {z : ℕ} (q : MvPolynomial (Fin (z + 1)) ℝ) (m : ℕ) :
    MvPolynomial (Fin z) ℝ :=
  ∑ β ∈ q.support.filter (fun β => β (Fin.natAdd z 0) = m),
    MvPolynomial.monomial
      (β.comapDomain (Fin.castAdd 1) (Fin.castAdd_injective z 1).injOn) (q.coeff β)

private theorem sliceLast_mem_restrictTotalDegree {z k : ℕ}
    {q : MvPolynomial (Fin (z + 1)) ℝ}
    (hq : q ∈ MvPolynomial.restrictTotalDegree (Fin (z + 1)) ℝ k) (m : ℕ) :
    sliceLast q m ∈ MvPolynomial.restrictTotalDegree (Fin z) ℝ k := by
  refine Submodule.sum_mem _ fun β hβ => ?_
  have hqdeg : q.totalDegree ≤ k :=
    (MvPolynomial.mem_restrictTotalDegree (Fin (z + 1)) k q).mp hq
  have hβdeg : β.degree ≤ k :=
    (MvPolynomial.le_totalDegree (Finset.mem_filter.mp hβ).1).trans hqdeg
  refine MvPolynomial.monomial_mem_restrictTotalDegree ?_ _
  rw [Finsupp.degree_eq_sum] at hβdeg ⊢
  rw [Fin.sum_univ_castSucc] at hβdeg
  have hle :
      ∑ i : Fin z,
        (β.comapDomain (Fin.castAdd 1) (Fin.castAdd_injective z 1).injOn) i ≤
      ∑ i : Fin z, β i.castSucc := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hcast : Fin.castAdd 1 i = i.castSucc := rfl
    simp [Finsupp.comapDomain_apply, hcast]
  omega

private theorem eval_append_eq_sum_sliceLast {z k : ℕ}
    {q : MvPolynomial (Fin (z + 1)) ℝ}
    (hq : q ∈ MvPolynomial.restrictTotalDegree (Fin (z + 1)) ℝ k)
    (u : Fin z → ℝ) (ν : ℝ) :
    MvPolynomial.eval (Fin.append u ![ν]) q =
      ∑ m ∈ Finset.range (k + 1), MvPolynomial.eval u (sliceLast q m) * ν ^ m := by
  conv_lhs => rw [q.as_sum, map_sum]
  have hterm :
      ∀ β ∈ q.support,
        MvPolynomial.eval (Fin.append u ![ν]) (MvPolynomial.monomial β (q.coeff β)) =
          MvPolynomial.eval u
              (MvPolynomial.monomial
                (β.comapDomain (Fin.castAdd 1) (Fin.castAdd_injective z 1).injOn)
                (q.coeff β)) *
            ν ^ β (Fin.natAdd z 0) := by
    intro β _
    simp only [MvPolynomial.eval_monomial, Finsupp.prod_fintype, pow_zero, implies_true,
      Fin.prod_univ_castSucc]
    have hleft :
        ∏ i : Fin z, Fin.append u ![ν] i.castSucc ^ β i.castSucc =
          ∏ i : Fin z,
            u i ^ (β.comapDomain (Fin.castAdd 1) (Fin.castAdd_injective z 1).injOn) i := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have hcast : i.castSucc = Fin.castAdd 1 i := rfl
      simp [hcast, Finsupp.comapDomain_apply]
    have hnat : Fin.last z = Fin.natAdd z 0 := rfl
    have hlast : Fin.append u ![ν] (Fin.last z) = ν := by
      simp [hnat]
    rw [hleft, hlast, hnat]
    ring
  rw [Finset.sum_congr rfl hterm]
  have hqdeg : q.totalDegree ≤ k :=
    (MvPolynomial.mem_restrictTotalDegree (Fin (z + 1)) k q).mp hq
  have hmaps : ∀ β ∈ q.support, β (Fin.natAdd z 0) ∈ Finset.range (k + 1) := by
    intro β hβ
    have hβdeg : β.degree ≤ k := (MvPolynomial.le_totalDegree hβ).trans hqdeg
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_castSucc] at hβdeg
    have hnat : Fin.last z = Fin.natAdd z 0 := rfl
    rw [hnat] at hβdeg
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [sliceLast, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [(Finset.mem_filter.mp hβ).2]

private theorem comapDomain_last_injective {z : ℕ} :
    Function.Injective fun β : Fin (z + 1) →₀ ℕ =>
      (β.comapDomain (Fin.castAdd 1) (Fin.castAdd_injective z 1).injOn,
        β (Fin.natAdd z 0)) := by
  intro β₁ β₂ h
  obtain ⟨hleft, hlast⟩ := Prod.mk.inj h
  ext i
  induction i using Fin.addCases with
  | left r =>
    have hr := DFunLike.congr_fun hleft r
    simpa [Finsupp.comapDomain_apply] using hr
  | right j =>
    fin_cases j
    exact hlast

private theorem coeff_sliceLast_self {z : ℕ} (q : MvPolynomial (Fin (z + 1)) ℝ)
    (β : Fin (z + 1) →₀ ℕ) :
    (sliceLast q (β (Fin.natAdd z 0))).coeff
        (β.comapDomain (Fin.castAdd 1) (Fin.castAdd_injective z 1).injOn) =
      q.coeff β := by
  rw [sliceLast, MvPolynomial.coeff_sum]
  by_cases hmem : β ∈ q.support
  · rw [Finset.sum_eq_single β]
    · simp
    · intro β' hβ' hne
      rw [MvPolynomial.coeff_monomial, ite_eq_right]
      intro hcomap
      exfalso
      apply hne
      apply comapDomain_last_injective
      exact Prod.ext hcomap (Finset.mem_filter.mp hβ').2
    · intro hnot
      exfalso
      exact hnot (Finset.mem_filter.mpr ⟨hmem, rfl⟩)
  · rw [Finset.sum_eq_zero]
    · exact (MvPolynomial.notMem_support_iff.mp hmem).symm
    · intro β' hβ'
      rw [MvPolynomial.coeff_monomial, ite_eq_right]
      intro hcomap
      exfalso
      have heq : β' = β :=
        comapDomain_last_injective (Prod.ext hcomap (Finset.mem_filter.mp hβ').2)
      subst heq
      exact hmem (Finset.mem_filter.mp hβ').1

private noncomputable def singleParamTrajEvalMap {d z k : ℕ}
    (g : Fin z → (Fin d → ℝ) → ℝ) (ν₁ Δν : ℝ) :
    MvPolynomial.restrictTotalDegree (Fin (z + 1)) ℝ k →ₗ[ℝ] ((Fin d → ℝ) × ℝ) → ℝ where
  toFun q p := MvPolynomial.eval (Fin.append (fun r => g r p.1) ![ν₁ + p.2 * Δν]) q.1
  map_add' q₁ q₂ := by
    funext p
    simp
  map_smul' a q := by
    funext p
    simp [smul_eq_mul]

private theorem singleParamTrajEvalMap_injective {d z k : ℕ}
    {g : Fin z → (Fin d → ℝ) → ℝ} (hg : IsAlgIndepUpToDegree g k)
    {ν₁ Δν : ℝ} (hΔν : Δν ≠ 0) :
    Function.Injective (singleParamTrajEvalMap (k := k) g ν₁ Δν) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  ext β
  by_cases hβ : β.degree ≤ k
  · have hvanish : ∀ (x : Fin d → ℝ) (ν : ℝ),
        MvPolynomial.eval (Fin.append (fun r => g r x) ![ν]) q.1 = 0 := by
      intro x ν
      have hS := congrFun hq (x, (ν - ν₁) / Δν)
      have harg : ν₁ + (ν - ν₁) / Δν * Δν = ν := by
        field_simp [hΔν]
        ring
      simpa [singleParamTrajEvalMap, harg] using hS
    have hslice_eval : ∀ (x : Fin d → ℝ) (m : ℕ), m ≤ k →
        MvPolynomial.eval (fun r => g r x) (sliceLast q.1 m) = 0 := by
      intro x m hm
      let P : Polynomial ℝ :=
        ∑ j ∈ Finset.range (k + 1),
          Polynomial.monomial j (MvPolynomial.eval (fun r => g r x) (sliceLast q.1 j))
      have hP : ∀ ν : ℝ, Polynomial.eval ν P = 0 := by
        intro ν
        change Polynomial.evalRingHom ν P = 0
        simp only [P, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
        rw [← eval_append_eq_sum_sliceLast q.2]
        exact hvanish x ν
      let S : Finset ℝ := (Finset.range (P.natDegree + 1)).image (Nat.cast : ℕ → ℝ)
      have hPzero : P = 0 :=
        Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P S
          (fun ν _ => hP ν)
          (by simp [S, Finset.card_image_of_injective _ Nat.cast_injective])
      have hcoeff := congrArg (Polynomial.lcoeff ℝ m) hPzero
      simp only [P, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_monomial,
        Finsupp.single_apply, Polynomial.coeff_zero, Finset.sum_ite_eq',
        Finset.mem_range.mpr (Nat.lt_succ_of_le hm), ↓reduceIte] at hcoeff
      exact hcoeff
    have hslice_zero : ∀ m ≤ k, sliceLast q.1 m = 0 := by
      intro m hm
      let s1 : MvPolynomial.restrictTotalDegree (Fin z) ℝ k :=
        ⟨sliceLast q.1 m, sliceLast_mem_restrictTotalDegree q.2 m⟩
      let s0 : MvPolynomial.restrictTotalDegree (Fin z) ℝ k := 0
      have heq : s1 = s0 := hg (funext fun x => by
        simp [s1, s0, hslice_eval x m hm])
      exact congrArg Subtype.val heq
    have hlast_le : β (Fin.natAdd z 0) ≤ k := by
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_castSucc] at hβ
      have hnat : Fin.last z = Fin.natAdd z 0 := rfl
      rw [hnat] at hβ
      omega
    rw [← coeff_sliceLast_self q.1 β, hslice_zero _ hlast_le]
    simp
  · exact MvPolynomial.coeff_eq_zero_of_mem_restrictTotalDegree q.2 (Nat.not_le.mp hβ)

private theorem range_singleParamTrajEvalMap {d z k : ℕ}
    (g : Fin z → (Fin d → ℝ) → ℝ) (ν₁ Δν : ℝ) :
    LinearMap.range (singleParamTrajEvalMap (k := k) g ν₁ Δν) =
      Submodule.span ℝ (Set.range (singleParamTrajFn (k := k) g ν₁ Δν)) := by
  let b := MvPolynomial.basisRestrictTotalDegree (Fin (z + 1)) ℝ k
  have hcomp :
      singleParamTrajEvalMap (k := k) g ν₁ Δν ∘ b = singleParamTrajFn (k := k) g ν₁ Δν := by
    funext β
    funext p
    simp [singleParamTrajEvalMap, b]
  rw [LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span, ← Set.range_comp, hcomp]

/-- **Equivalence Theorem for Basis Functions** (`3paper.tex:228-233`, Equations (4)--(8)):
when `Δν ≠ 0`, at least one forcing component has `ΔΦ j₀ ≠ 0`, and `g_0, ..., g_{z-1}` are
algebraically independent up to degree `k`:
1. The trajectory function spans of the multi-parameter and single-driving-variable monomial
   libraries coincide (`Eq. (6)`).
2. The column spaces of the sampled feature matrices $\Theta_{\bm{\Phi}}$ and $\Theta_\nu$
   coincide (`Eq. (8)`).
3. Both trajectory function spans have dimension $Q = \binom{z + 1 + k}{k}$ (`Eq. (7)`).
4. Whenever $\Theta_\nu$ has injective column action (full column rank), its column space has
   dimension $Q = \binom{z + 1 + k}{k}$. -/
theorem equivalence_theorem_basis_functions {T d z n : ℕ}
    (g : Fin z → (Fin d → ℝ) → ℝ) (X : Fin T → Fin d → ℝ) (Φ₁ ΔΦ : Fin n → ℝ)
    {ν₁ Δν : ℝ} (hΔν : Δν ≠ 0) (hj₀ : ∃ j₀ : Fin n, ΔΦ j₀ ≠ 0)
    (s : Fin (T - 1) → ℝ) (k : ℕ) (hg : IsAlgIndepUpToDegree g k) :
    Submodule.span ℝ (Set.range (multiParamTrajFn (k := k) g Φ₁ ΔΦ)) =
        Submodule.span ℝ (Set.range (singleParamTrajFn (k := k) g ν₁ Δν)) ∧
      LinearMap.range (multiParamFeatureMatrix g X Φ₁ ΔΦ s k).mulVecLin =
        LinearMap.range (singleParamFeatureMatrix g X ν₁ Δν s k).mulVecLin ∧
      (Module.finrank ℝ (Submodule.span ℝ (Set.range (singleParamTrajFn (k := k) g ν₁ Δν))) =
          (z + 1 + k).choose k ∧
        Module.finrank ℝ (Submodule.span ℝ (Set.range (multiParamTrajFn (k := k) g Φ₁ ΔΦ))) =
          (z + 1 + k).choose k) ∧
      ((hfull : Function.Injective (singleParamFeatureMatrix g X ν₁ Δν s k).mulVec) →
        Module.finrank ℝ (LinearMap.range (singleParamFeatureMatrix g X ν₁ Δν s k).mulVecLin) =
          (z + 1 + k).choose k) := by
  obtain ⟨j₀, hΔφ⟩ := hj₀
  have hspan :
      Submodule.span ℝ (Set.range (multiParamTrajFn (k := k) g Φ₁ ΔΦ)) =
        Submodule.span ℝ (Set.range (singleParamTrajFn (k := k) g ν₁ Δν)) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨α, rfl⟩
      have heq :
          multiParamTrajFn (k := k) g Φ₁ ΔΦ α =
            ∑ β : SingleParamMonom z k,
              forwardCoeffMatrix (z := z) (n := n) (k := k) Φ₁ ΔΦ ν₁ Δν α β •
                singleParamTrajFn (k := k) g ν₁ Δν β := by
        funext p
        rw [multiParamTrajFn_eq_sum_singleParamTrajFn (ν₁ := ν₁) g Φ₁ ΔΦ hΔν α p]
        simp [smul_eq_mul]
      rw [heq]
      exact Submodule.sum_mem _ fun β _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩)
    · rintro _ ⟨β, rfl⟩
      have heq :
          singleParamTrajFn (k := k) g ν₁ Δν β =
            ∑ α : MultiParamMonom z n k,
              backwardCoeffMatrix (z := z) (n := n) (k := k) Φ₁ ΔΦ ν₁ Δν j₀ β α •
                multiParamTrajFn (k := k) g Φ₁ ΔΦ α := by
        funext p
        rw [singleParamTrajFn_eq_sum_multiParamTrajFn (Φ₁ := Φ₁) g ν₁ Δν hΔφ β p]
        simp [smul_eq_mul]
      rw [heq]
      exact Submodule.sum_mem _ fun α _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)
  have hcol :
      LinearMap.range (multiParamFeatureMatrix g X Φ₁ ΔΦ s k).mulVecLin =
        LinearMap.range (singleParamFeatureMatrix g X ν₁ Δν s k).mulVecLin := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      rw [Matrix.mulVecLin_apply, multiParamFeatureMatrix_eq_mul_transpose g X Φ₁ ΔΦ hΔν s k,
        ← Matrix.mulVec_mulVec]
      exact ⟨(forwardCoeffMatrix (z := z) (n := n) (k := k) Φ₁ ΔΦ ν₁ Δν)ᵀ.mulVec v, rfl⟩
    · rintro _ ⟨w, rfl⟩
      rw [Matrix.mulVecLin_apply, singleParamFeatureMatrix_eq_mul_transpose g X ν₁ Δν hΔφ s k,
        ← Matrix.mulVec_mulVec]
      exact ⟨(backwardCoeffMatrix (z := z) (n := n) (k := k) Φ₁ ΔΦ ν₁ Δν j₀)ᵀ.mulVec w, rfl⟩
  have heq_equiv :
      MvPolynomial.restrictTotalDegree (Fin (z + 1)) ℝ k ≃ₗ[ℝ]
        LinearMap.range (singleParamTrajEvalMap (k := k) g ν₁ Δν) :=
    LinearEquiv.ofInjective _ (singleParamTrajEvalMap_injective hg hΔν)
  have hdim_single :
      Module.finrank ℝ (Submodule.span ℝ (Set.range (singleParamTrajFn (k := k) g ν₁ Δν))) =
        (z + 1 + k).choose k := by
    rw [← range_singleParamTrajEvalMap, ← heq_equiv.finrank_eq,
      MvPolynomial.finrank_restrictTotalDegree]
  refine ⟨hspan, hcol, ⟨hdim_single, hspan ▸ hdim_single⟩, fun hfull => ?_⟩
  have hmat_equiv :
      (SingleParamMonom z k → ℝ) ≃ₗ[ℝ]
        LinearMap.range (singleParamFeatureMatrix g X ν₁ Δν s k).mulVecLin :=
    LinearEquiv.ofInjective _ hfull
  rw [← hmat_equiv.finrank_eq, Module.finrank_fintype_fun_eq_card, card_singleParamMonom]

/-! ### Counterexample when `Δν = 0` (`README.md#formalization-notes`) -/

/-- Counterexample showing that the unconstrained statement "for all `ν₁, Δν ∈ ℝ`" in the
Equivalence Theorem (`3paper.tex:228`) fails at `Δν = 0`: with `d = 1, n = 1, z = 1, k = 1,
T = 3`, `g 0 x = x 0`, `X = ![![0], ![1], ![4]]`, `s = ![1, 1]`, `Φ₁ = ![0]`, `ΔΦ = ![1]`,
`ν₁ = 0`, and `Δν = 0`, all standing assumptions hold, yet $\mathrm{Col}(\Theta_{\bm{\Phi}})
\neq \mathrm{Col}(\Theta_\nu)$ and $\dim \mathrm{Col}(\Theta_\nu) \neq 3$. -/
theorem counterexample_zero_delta_nu :
    let d := 1
    let n := 1
    let z := 1
    let k := 1
    let T := 3
    let g : Fin z → (Fin d → ℝ) → ℝ := fun _ x => x 0
    let X : Fin T → Fin d → ℝ := ![ ![0], ![1], ![4] ]
    let s : Fin (T - 1) → ℝ := ![1, 1]
    let Φ₁ : Fin n → ℝ := ![0]
    let ΔΦ : Fin n → ℝ := ![1]
    let ν₁ : ℝ := 0
    let Δν : ℝ := 0
    IsBinarySignSequence s ∧
      (∃ j₀ : Fin n, ΔΦ j₀ ≠ 0) ∧
      IsAlgIndepUpToDegree g k ∧
      LinearMap.range (multiParamFeatureMatrix g X Φ₁ ΔΦ s k).mulVecLin ≠
        LinearMap.range (singleParamFeatureMatrix g X ν₁ Δν s k).mulVecLin ∧
      Module.finrank ℝ (LinearMap.range (singleParamFeatureMatrix g X ν₁ Δν s k).mulVecLin) ≠
        (z + 1 + k).choose k := by
  dsimp only
  let g : Fin 1 → (Fin 1 → ℝ) → ℝ := fun _ x => x 0
  let X : Fin 3 → Fin 1 → ℝ := ![ ![0], ![1], ![4] ]
  let s : Fin (3 - 1) → ℝ := ![1, 1]
  let Φ₁ : Fin 1 → ℝ := ![0]
  let ΔΦ : Fin 1 → ℝ := ![1]
  let ν₁ : ℝ := 0
  let Δν : ℝ := 0
  have hs : IsBinarySignSequence s := by
    rw [isBinarySignSequence_iff]
    rintro ⟨_ | _ | i, hi⟩ <;> simp [s]
  have hj₀ : ∃ j₀ : Fin 1, ΔΦ j₀ ≠ 0 := ⟨0, by simp [ΔΦ]⟩
  have hg : IsAlgIndepUpToDegree g 1 := by
    rw [isAlgIndepUpToDegree_iff]
    intro p₁ p₂ hp
    apply Subtype.ext
    apply MvPolynomial.ext
    intro α
    by_cases hα : α.degree ≤ 1
    · rw [Finsupp.degree_eq_sum, Fin.sum_univ_one] at hα
      have heval_form : ∀ (q : MvPolynomial.restrictTotalDegree (Fin 1) ℝ 1) (t : ℝ),
          MvPolynomial.eval (fun _ : Fin 1 => t) q.1 =
            q.1.coeff 0 + q.1.coeff (Finsupp.single 0 1) * t := by
        intro q t
        rw [q.1.as_sum, map_sum]
        have hsub : q.1.support ⊆ {0, Finsupp.single 0 1} := by
          intro β hβ
          have hqdeg : q.1.totalDegree ≤ 1 :=
            (MvPolynomial.mem_restrictTotalDegree (Fin 1) 1 q.1).mp q.2
          have hβdeg : β.degree ≤ 1 := (MvPolynomial.le_totalDegree hβ).trans hqdeg
          rw [Finsupp.degree_eq_sum, Fin.sum_univ_one] at hβdeg
          simp only [Finset.mem_insert, Finset.mem_singleton]
          interval_cases h0 : β 0
          · left
            refine Finsupp.ext fun i => ?_
            fin_cases i
            exact h0
          · right
            refine Finsupp.ext fun i => ?_
            fin_cases i
            simp [h0]
        rw [Finset.sum_subset hsub (fun β _ hnot => by
          simp [MvPolynomial.notMem_support_iff.mp hnot])]
        rw [Finset.sum_pair (by
          intro h01
          have := DFunLike.congr_fun h01 0
          simp at this)]
        simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype]
      have hp0 : MvPolynomial.eval (fun _ : Fin 1 => (0 : ℝ)) p₁.1 =
          MvPolynomial.eval (fun _ : Fin 1 => (0 : ℝ)) p₂.1 := by
        simpa [g] using congrFun hp ![0]
      have hp1 : MvPolynomial.eval (fun _ : Fin 1 => (1 : ℝ)) p₁.1 =
          MvPolynomial.eval (fun _ : Fin 1 => (1 : ℝ)) p₂.1 := by
        simpa [g] using congrFun hp ![1]
      rw [heval_form p₁ 0, heval_form p₂ 0] at hp0
      rw [heval_form p₁ 1, heval_form p₂ 1] at hp1
      interval_cases h0 : α 0
      · have hα0 : α = 0 := by
          refine Finsupp.ext fun i => ?_
          fin_cases i
          exact h0
        subst hα0
        linarith
      · have hα1 : α = Finsupp.single 0 1 := by
          refine Finsupp.ext fun i => ?_
          fin_cases i
          simp [h0]
        subst hα1
        linarith
    · rw [MvPolynomial.coeff_eq_zero_of_mem_restrictTotalDegree p₁.2 (Nat.not_le.mp hα),
        MvPolynomial.coeff_eq_zero_of_mem_restrictTotalDegree p₂.2 (Nat.not_le.mp hα)]
  have h0app : ∀ (u : Fin 1 → ℝ) (w : Fin 1 → ℝ), Fin.append u w 0 = u 0 :=
    fun u w => Fin.append_left u w 0
  have h1app : ∀ (u : Fin 1 → ℝ) (w : Fin 1 → ℝ), Fin.append u w 1 = w 0 :=
    fun u w => Fin.append_right u w 0
  have hrel_single :
      ∀ w ∈ LinearMap.range (singleParamFeatureMatrix g X ν₁ Δν s 1).mulVecLin,
        w 2 - 4 * w 1 + 3 * w 0 = 0 := by
    rintro _ ⟨v, rfl⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, singleParamFeatureMatrix_apply,
      singleParamBasisFn_apply, auxDrivingTrajectory_def, ν₁, Δν, mul_zero, add_zero]
    have hterm :
        ∀ β : SingleParamMonom 1 1,
          (MvPolynomial.eval (Fin.append (fun r => g r (X 2)) ![0])
                  (MvPolynomial.monomial β.1 1) -
                4 *
                  MvPolynomial.eval (Fin.append (fun r => g r (X 1)) ![0])
                    (MvPolynomial.monomial β.1 1) +
                3 *
                  MvPolynomial.eval (Fin.append (fun r => g r (X 0)) ![0])
                    (MvPolynomial.monomial β.1 1)) *
              v β =
            0 := by
      intro β
      have hdeg := β.2
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ, Fin.sum_univ_one] at hdeg
      have h0le : β.1 0 ≤ 1 := by omega
      have h1le : β.1 (Fin.succ 0) ≤ 1 := by omega
      simp only [MvPolynomial.eval_monomial, Finsupp.prod_fintype, pow_zero, implies_true,
        Fin.prod_univ_succ, one_mul, h0app]
      interval_cases h0 : β.1 0 <;> interval_cases h1 : β.1 (Fin.succ 0)
      · norm_num
      · simp [g, X, h1app]
      · simp [g, X]
      · omega
    calc
      (∑ β : SingleParamMonom 1 1,
            MvPolynomial.eval (Fin.append (fun r => g r (X 2)) ![0])
                (MvPolynomial.monomial β.1 1) *
              v β) -
          4 *
            ∑ β : SingleParamMonom 1 1,
              MvPolynomial.eval (Fin.append (fun r => g r (X 1)) ![0])
                  (MvPolynomial.monomial β.1 1) *
                v β +
          3 *
            ∑ β : SingleParamMonom 1 1,
              MvPolynomial.eval (Fin.append (fun r => g r (X 0)) ![0])
                  (MvPolynomial.monomial β.1 1) *
                v β =
        ∑ β : SingleParamMonom 1 1,
          (MvPolynomial.eval (Fin.append (fun r => g r (X 2)) ![0])
                (MvPolynomial.monomial β.1 1) -
              4 *
                MvPolynomial.eval (Fin.append (fun r => g r (X 1)) ![0])
                  (MvPolynomial.monomial β.1 1) +
              3 *
                MvPolynomial.eval (Fin.append (fun r => g r (X 0)) ![0])
                  (MvPolynomial.monomial β.1 1)) *
            v β := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun β _ => by ring
      _ = 0 := Finset.sum_eq_zero fun β _ => hterm β
  let αΦ : MultiParamMonom 1 1 1 :=
    ⟨Finsupp.single 1 1, by simp [Finsupp.degree_single]⟩
  let w₀ : Fin 3 → ℝ := (multiParamFeatureMatrix g X Φ₁ ΔΦ s 1).mulVec (Pi.single αΦ 1)
  have hw₀_mem : w₀ ∈ LinearMap.range (multiParamFeatureMatrix g X Φ₁ ΔΦ s 1).mulVecLin :=
    ⟨Pi.single αΦ 1, rfl⟩
  have hw₀_val : w₀ 0 = 0 ∧ w₀ 1 = 1 ∧ w₀ 2 = 2 := by
    have hcum0 : cumSignSum s 0 = 0 := by simp [cumSignSum_def]
    have hcum1 : cumSignSum s 1 = 1 := by
      simp [cumSignSum_def, s]
    have hcum2 : cumSignSum s 2 = 2 := by
      rw [show (2 : Fin 3) = ⟨1 + 1, by omega⟩ from rfl, cumSignSum_succ s 1 (by omega)]
      change cumSignSum s 1 + s ⟨1, by omega⟩ = 2
      rw [hcum1]
      simp [s]
      norm_num
    have heval_coord : ∀ (m : Fin 3),
        (multiParamFeatureMatrix g X Φ₁ ΔΦ s 1).mulVec (Pi.single αΦ 1) m =
          Φ₁ 0 + cumSignSum s m * ΔΦ 0 := by
      intro m
      rw [Matrix.mulVec_single]
      simp only [Pi.smul_apply, op_smul_eq_smul, smul_eq_mul, one_mul, Matrix.col_apply,
        multiParamFeatureMatrix_apply, multiParamBasisFn_apply, αΦ, MvPolynomial.eval_monomial]
      rw [Finsupp.prod_single_index (by simp), pow_one, h1app]
      exact forcingTrajectory_def Φ₁ ΔΦ s m 0
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [w₀]
      rw [heval_coord 0, hcum0]
      simp [Φ₁, ΔΦ]
    · dsimp only [w₀]
      rw [heval_coord 1, hcum1]
      simp [Φ₁, ΔΦ]
    · dsimp only [w₀]
      rw [heval_coord 2, hcum2]
      simp [Φ₁, ΔΦ]
  have hcol_ne :
      LinearMap.range (multiParamFeatureMatrix g X Φ₁ ΔΦ s 1).mulVecLin ≠
        LinearMap.range (singleParamFeatureMatrix g X ν₁ Δν s 1).mulVecLin := by
    intro heq
    have hmem : w₀ ∈ LinearMap.range (singleParamFeatureMatrix g X ν₁ Δν s 1).mulVecLin :=
      heq ▸ hw₀_mem
    have h0 := hrel_single w₀ hmem
    linarith [hw₀_val.1, hw₀_val.2.1, hw₀_val.2.2]
  have hdim_ne :
      Module.finrank ℝ (LinearMap.range (singleParamFeatureMatrix g X ν₁ Δν s 1).mulVecLin) ≠
        (1 + 1 + 1).choose 1 := by
    let ℓ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun w => w 2 - 4 * w 1 + 3 * w 0
        map_add' := fun u v => by simp; ring
        map_smul' := fun a u => by simp [smul_eq_mul]; ring }
    have hle_ker :
        LinearMap.range (singleParamFeatureMatrix g X ν₁ Δν s 1).mulVecLin ≤ LinearMap.ker ℓ := by
      intro w hw
      exact LinearMap.mem_ker.mpr (hrel_single w hw)
    have hker_ne_top : LinearMap.ker ℓ ≠ ⊤ := by
      intro htop
      have h1 : (![0, 0, 1] : Fin 3 → ℝ) ∈ LinearMap.ker ℓ := by
        rw [htop]
        trivial
      have h2 := LinearMap.mem_ker.mp h1
      simp [ℓ] at h2
    have hlt :
        Module.finrank ℝ (LinearMap.range (singleParamFeatureMatrix g X ν₁ Δν s 1).mulVecLin) <
          Module.finrank ℝ (Fin 3 → ℝ) :=
      (Submodule.finrank_mono hle_ker).trans_lt (Submodule.finrank_lt hker_ne_top)
    have hfin : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
    have hchoose : (1 + 1 + 1).choose 1 = 3 := by decide
    omega
  exact ⟨hs, hj₀, hg, hcol_ne, hdim_ne⟩

end Papers.arxiv_2605_13878
