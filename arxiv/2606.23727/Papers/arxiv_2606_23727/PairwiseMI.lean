module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ammar Daskin, "Pauli-Z Moment Matrices in
   the Variational Quantum Power Method: Goemans-Williamson Rounding, Qubit Locking, and a
   Correlation-Based Circuit-Cutting Heuristic", arXiv:2606.23727,
   https://arxiv.org/abs/2606.23727. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23727.CircuitCutting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pairwise Two-Qubit Mutual Information and Entangled Counterexample

This module formalizes Section 4.2 of *Certifying Quantum Optimization and Circuit Cutting by
Using Quantum--Classical Moment Duality* (`arXiv:2606.23727`, `main.tex`).

## Main definitions

* `Papers.arxiv_2606_23727.pairwiseMutualInfo`: pairwise two-qubit quantum mutual information
  `I(i:j) = S(ρ_i) + S(ρ_j) - S(ρ_{ij})` (Eq. `eq:pairwiseMI`).
* `Papers.arxiv_2606_23727.p4ClusterState`: the 4-qubit linear cluster state `|G_{P_4}⟩`.

## Main results

* `Papers.arxiv_2606_23727.pairwiseMutualInfo_eq_zero_of_prodState`: forward direction showing
  that if `|ψ⟩` factorizes across `(S, Sᶜ)`, then `I(i:j) = 0` for all `i ∈ S` and `j ∉ S`.
* `Papers.arxiv_2606_23727.pairwiseMutualInfo_zero_not_prodState_counterexample`: counterexample
  to the converse claimed at `main.tex:567`, showing that the 4-qubit linear cluster state
  satisfies `I(i:j) = 0` for all `i ∈ {0, 1}` and `j ∈ {2, 3}` while having reduced purity `1/2`
  and failing to factorize across `({0, 1}, {2, 3})`.
-/

public section

open Matrix Real
open scoped Kronecker ComplexOrder

namespace Papers.arxiv_2606_23727

section PairwiseMI

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Pairwise two-qubit quantum mutual information `I(i:j) = S(ρ_i) + S(ρ_j) - S(ρ_{ij})`
(Section 4.2, Eq. `eq:pairwiseMI`). -/
noncomputable def pairwiseMutualInfo (ρ : Matrix (V → Bool) (V → Bool) ℂ) (i j : V) : ℝ :=
  Cslib.Quantum.vonNeumannEntropy (reducedStateLeft {i} ρ) +
    Cslib.Quantum.vonNeumannEntropy (reducedStateLeft {j} ρ) -
    Cslib.Quantum.vonNeumannEntropy (reducedStateLeft {i, j} ρ)

omit [Fintype V] in
/-- Helper factoring a single-coordinate sum over a subset `A : Finset V` into a sum over
`A \ {q}`. -/
private theorem sum_sub_single_eq_filter {A : Finset V} (q : V) (hq : q ∈ A)
    (b b' : Bool) (φ : EuclideanSpace ℂ ({k // k ∈ A} → Bool)) :
    let extA (c : Bool) (r : {k // k ∈ A \ {q}} → Bool) : {k // k ∈ A} → Bool :=
      fun ⟨k, hk⟩ ↦ if hkq : k = q then c else r ⟨k, Finset.mem_sdiff.mpr ⟨hk, by simp [hkq]⟩⟩
    (∑ r : {k // k ∈ A \ {q}} → Bool, φ.ofLp (extA b r) * star (φ.ofLp (extA b' r))) =
      ∑ a : {k // k ∈ A} → Bool,
        if a ⟨q, hq⟩ = b then φ.ofLp a * star (φ.ofLp (Function.update a ⟨q, hq⟩ b')) else 0 := by
  intro extA
  let splitA : (Bool × ({k // k ∈ A \ {q}} → Bool)) ≃ ({k // k ∈ A} → Bool) :=
    { toFun := fun ⟨c, r⟩ ↦ extA c r
      invFun := fun a ↦ (a ⟨q, hq⟩, fun ⟨k, hk⟩ ↦ a ⟨k, (Finset.mem_sdiff.mp hk).1⟩)
      left_inv := fun ⟨c, r⟩ ↦ by
        ext
        · simp [extA]
        · rename_i x
          have hne : x.1 ≠ q := by
            have := (Finset.mem_sdiff.mp x.2).2; simpa using this
          simp [extA, hne]
      right_inv := fun a ↦ by
        ext ⟨k, hk⟩
        by_cases hkq : k = q
        · subst hkq; simp [extA]
        · simp [extA, hkq] }
  symm
  rw [← Fintype.sum_equiv splitA _ _ (fun _ ↦ rfl), Fintype.sum_prod_type, Finset.sum_eq_single b]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h1 : extA b r ⟨q, hq⟩ = b := by simp [extA]
    have h2 : Function.update (extA b r) ⟨q, hq⟩ b' = extA b' r := by
      ext ⟨k, hk⟩
      by_cases hkq : k = q
      · subst hkq; simp [extA]
      · simp [extA, hkq]
    change (if extA b r ⟨q, hq⟩ = b then
      φ.ofLp (extA b r) * star (φ.ofLp (Function.update (extA b r) ⟨q, hq⟩ b')) else 0) = _
    rw [h1, h2]
    simp
  · intro c _ hc
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have h1 : extA c r ⟨q, hq⟩ = c := by simp [extA]
    change (if extA c r ⟨q, hq⟩ = b then _ else 0) = 0
    rw [h1]
    simp [hc]
  · simp

/-- **Forward Direction of Section 4.2**: If a pure state factorizes across `(S, Sᶜ)`, then the
pairwise two-qubit mutual information `I(i:j)` vanishes for every `i ∈ S` and `j ∉ S`. -/
theorem pairwiseMutualInfo_eq_zero_of_prodState (S : Finset V)
    {ψ : EuclideanSpace ℂ (V → Bool)}
    {φS : EuclideanSpace ℂ ({k // k ∈ S} → Bool)}
    {φT : EuclideanSpace ℂ ({k // k ∉ S} → Bool)}
    (hφS : ‖φS‖ = 1) (hφT : ‖φT‖ = 1)
    (hprod : bipartiteVec S ψ = Cslib.Quantum.prodState φS φT)
    {i j : V} (hi : i ∈ S) (hj : j ∉ S) :
    pairwiseMutualInfo (Cslib.Quantum.pureState ψ) i j = 0 := by
  have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
  have hψ_norm : ‖ψ‖ = 1 := by
    rw [← norm_bipartiteVec S ψ, hprod, Cslib.Quantum.norm_prodState, hφS, hφT, mul_one]
  have hρ_sub : ∀ A : Finset V,
      Cslib.Quantum.IsDensityMatrix (reducedStateLeft A (Cslib.Quantum.pureState ψ)) := fun A ↦ by
    rw [reducedStateLeft_eq]
    apply isDensityMatrix_partialTraceRight
    rw [bipartiteMatrix_pureState]
    exact Cslib.Quantum.isDensityMatrix_pureState (by rw [norm_bipartiteVec, hψ_norm])
  have hρi := hρ_sub {i}
  have hρj := hρ_sub {j}
  let eIJ : ({k // k ∈ ({i, j} : Finset V)} → Bool) ≃
      ({k // k ∈ ({i} : Finset V)} → Bool) × ({k // k ∈ ({j} : Finset V)} → Bool) :=
    { toFun := fun f ↦
        (fun a ↦ f ⟨a.1, by simp [Finset.mem_singleton.mp a.2]⟩,
         fun b ↦ f ⟨b.1, by simp [Finset.mem_singleton.mp b.2]⟩)
      invFun := fun p ⟨k, hk⟩ ↦
        if hki : k = i then p.1 ⟨i, by simp⟩ else p.2 ⟨j, by simp⟩
      left_inv := fun f ↦ by
        ext ⟨k, hk⟩
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · simp
        · have hkj : k = j := Finset.mem_singleton.mp hk'
          subst hkj; simp [hij.symm]
      right_inv := fun ⟨f1, f2⟩ ↦ by
        ext ⟨k, hk⟩
        · have hki : k = i := Finset.mem_singleton.mp hk
          subst hki; simp
        · have hkj : k = j := Finset.mem_singleton.mp hk
          subst hkj; simp [hij.symm] }
  let P : Matrix ({k // k ∈ ({i, j} : Finset V)} → Bool)
      (({k // k ∈ ({i} : Finset V)} → Bool) × ({k // k ∈ ({j} : Finset V)} → Bool)) ℂ :=
    Matrix.of fun x y ↦ if eIJ x = y then 1 else 0
  have hP_iso : Pᴴ * P = 1 := by
    ext y y'
    rw [Matrix.mul_apply, Matrix.one_apply,
      Finset.sum_eq_single (eIJ.symm y) (fun x _ hx ↦ by
        have hne : eIJ x ≠ y := fun h ↦ hx (eIJ.injective (by simpa using h))
        simp [P, conjTranspose_apply, hne]) (by simp)]
    simp only [P, conjTranspose_apply, Matrix.of_apply, Equiv.apply_symm_apply, ↓reduceIte,
      star_one, one_mul]
  have hψ_entry : ∀ z : V → Bool,
      ψ.ofLp z = φS.ofLp (splitBitsEquiv S z).1 * φT.ofLp (splitBitsEquiv S z).2 := fun z ↦ by
    have h := congrFun (congrArg WithLp.ofLp hprod) (splitBitsEquiv S z)
    simpa [bipartiteVec_apply, Cslib.Quantum.prodState_apply] using h
  have hsumS : (∑ a : {k // k ∈ S} → Bool, φS.ofLp a * star (φS.ofLp a)) = 1 := by
    have h := Cslib.Quantum.trace_pureState φS
    rw [hφS, one_pow, Complex.ofReal_one] at h
    simpa [Matrix.trace, Matrix.diag_apply, Cslib.Quantum.pureState_apply] using h
  have hsumT : (∑ b : {k // k ∉ S} → Bool, φT.ofLp b * star (φT.ofLp b)) = 1 := by
    have h := Cslib.Quantum.trace_pureState φT
    rw [hφT, one_pow, Complex.ofReal_one] at h
    simpa [Matrix.trace, Matrix.diag_apply, Cslib.Quantum.pureState_apply] using h
  -- Rewrite `φT` over `{k // k ∈ Sᶜ}` for uniform treatment with `sum_sub_single_eq_filter`
  let eCompl : ({k // k ∈ Sᶜ} → Bool) ≃ ({k // k ∉ S} → Bool) :=
    Equiv.arrowCongr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl) (Equiv.refl Bool)
  let φTc : EuclideanSpace ℂ ({k // k ∈ Sᶜ} → Bool) :=
    WithLp.toLp 2 fun d ↦ φT.ofLp (eCompl d)
  let mS (b b' : Bool) : ℂ :=
    ∑ a : {k // k ∈ S} → Bool,
      if a ⟨i, hi⟩ = b then φS.ofLp a * star (φS.ofLp (Function.update a ⟨i, hi⟩ b')) else 0
  let mT (c c' : Bool) : ℂ :=
    ∑ d : {k // k ∈ Sᶜ} → Bool,
      if d ⟨j, Finset.mem_compl.mpr hj⟩ = c then
        φTc.ofLp d * star (φTc.ofLp (Function.update d ⟨j, Finset.mem_compl.mpr hj⟩ c')) else 0
  let extS (b : Bool) (rS : {k // k ∈ S \ {i}} → Bool) : {k // k ∈ S} → Bool :=
    fun ⟨k, hk⟩ ↦ if hki : k = i then b else rS ⟨k, Finset.mem_sdiff.mpr ⟨hk, by simp [hki]⟩⟩
  let extTc (c : Bool) (rT : {k // k ∈ Sᶜ \ {j}} → Bool) : {k // k ∈ Sᶜ} → Bool :=
    fun ⟨k, hk⟩ ↦ if hkj : k = j then c else rT ⟨k, Finset.mem_sdiff.mpr ⟨hk, by simp [hkj]⟩⟩
  have hredI : ∀ f f' : {k // k ∈ ({i} : Finset V)} → Bool,
      reducedStateLeft {i} (Cslib.Quantum.pureState ψ) f f' =
        mS (f ⟨i, by simp⟩) (f' ⟨i, by simp⟩) := by
    intro f f'
    rw [reducedStateLeft_apply]
    let eRest : ({k // k ∉ ({i} : Finset V)} → Bool) ≃
        ({k // k ∈ S \ {i}} → Bool) × ({k // k ∉ S} → Bool) :=
      { toFun := fun r ↦
          (fun ⟨k, hk⟩ ↦ r ⟨k, (Finset.mem_sdiff.mp hk).2⟩,
           fun ⟨k, hk⟩ ↦ r ⟨k, by simp only [Finset.mem_singleton]; exact fun h ↦ hk (h ▸ hi)⟩)
        invFun := fun ⟨rS, rT⟩ ⟨k, hk⟩ ↦
          if hkS : k ∈ S then rS ⟨k, Finset.mem_sdiff.mpr ⟨hkS, hk⟩⟩ else rT ⟨k, hkS⟩
        left_inv := fun r ↦ by ext ⟨k, hk⟩; by_cases hkS : k ∈ S <;> simp [hkS]
        right_inv := fun ⟨rS, rT⟩ ↦ by
          ext ⟨k, hk⟩
          · simp [(Finset.mem_sdiff.mp hk).1]
          · simp [hk] }
    rw [← Fintype.sum_equiv eRest.symm _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    have hsplit : ∀ (g : {k // k ∈ ({i} : Finset V)} → Bool) rS rT,
        (splitBitsEquiv S) ((splitBitsEquiv {i}).symm (g, eRest.symm (rS, rT))) =
          (extS (g ⟨i, by simp⟩) rS, rT) := fun g rS rT ↦ by
      ext ⟨k, hk⟩
      · rw [splitBitsEquiv_fst]
        by_cases hki : k = i
        · subst hki
          rw [splitBitsEquiv_symm_of_mem {k} g _ (Finset.mem_singleton_self k)]
          simp [extS]
        · have hkn : k ∉ ({i} : Finset V) := by simp [hki]
          rw [splitBitsEquiv_symm_of_notMem {i} g _ hkn]
          simp [extS, eRest, hk, hki]
      · rw [splitBitsEquiv_snd]
        have hki : k ≠ i := fun h ↦ hk (h ▸ hi)
        have hkn : k ∉ ({i} : Finset V) := by simp [hki]
        rw [splitBitsEquiv_symm_of_notMem {i} g _ hkn]
        simp [eRest, hk]
    have hterm :
        (∑ rS : {k // k ∈ S \ {i}} → Bool, ∑ rT : {k // k ∉ S} → Bool,
            Cslib.Quantum.pureState ψ ((splitBitsEquiv {i}).symm (f, eRest.symm (rS, rT)))
              ((splitBitsEquiv {i}).symm (f', eRest.symm (rS, rT)))) =
          (∑ rS : {k // k ∈ S \ {i}} → Bool,
              φS.ofLp (extS (f ⟨i, by simp⟩) rS) * star (φS.ofLp (extS (f' ⟨i, by simp⟩) rS))) *
            ∑ rT : {k // k ∉ S} → Bool, φT.ofLp rT * star (φT.ofLp rT) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun rS _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun rT _ ↦ ?_
      simp only [Cslib.Quantum.pureState_apply, hψ_entry, hsplit, star_mul]
      ring
    rw [hterm, hsumT, mul_one]
    exact sum_sub_single_eq_filter i hi _ _ φS
  have hredJ : ∀ g g' : {k // k ∈ ({j} : Finset V)} → Bool,
      reducedStateLeft {j} (Cslib.Quantum.pureState ψ) g g' =
        mT (g ⟨j, by simp⟩) (g' ⟨j, by simp⟩) := by
    intro g g'
    rw [reducedStateLeft_apply]
    let eRest : ({k // k ∉ ({j} : Finset V)} → Bool) ≃
        ({k // k ∈ S} → Bool) × ({k // k ∈ Sᶜ \ {j}} → Bool) :=
      { toFun := fun r ↦
          (fun ⟨k, hk⟩ ↦ r ⟨k, by simp only [Finset.mem_singleton]; exact fun h ↦ hj (h ▸ hk)⟩,
           fun ⟨k, hk⟩ ↦ r ⟨k, (Finset.mem_sdiff.mp hk).2⟩)
        invFun := fun ⟨rS, rT⟩ ⟨k, hk⟩ ↦
          if hkS : k ∈ S then rS ⟨k, hkS⟩
          else rT ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hkS, hk⟩⟩
        left_inv := fun r ↦ by ext ⟨k, hk⟩; by_cases hkS : k ∈ S <;> simp [hkS]
        right_inv := fun ⟨rS, rT⟩ ↦ by
          ext ⟨k, hk⟩
          · simp [hk]
          · have hkS : k ∉ S := Finset.mem_compl.mp (Finset.mem_sdiff.mp hk).1
            simp [hkS] }
    rw [← Fintype.sum_equiv eRest.symm _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    have hsplit : ∀ (h : {k // k ∈ ({j} : Finset V)} → Bool) rS rT,
        (splitBitsEquiv S) ((splitBitsEquiv {j}).symm (h, eRest.symm (rS, rT))) =
          (rS, eCompl (extTc (h ⟨j, by simp⟩) rT)) := fun h rS rT ↦ by
      ext ⟨k, hk⟩
      · rw [splitBitsEquiv_fst]
        have hkj : k ≠ j := fun h' ↦ hj (h' ▸ hk)
        have hkn : k ∉ ({j} : Finset V) := by simp [hkj]
        rw [splitBitsEquiv_symm_of_notMem {j} h _ hkn]
        simp [eRest, hk]
      · rw [splitBitsEquiv_snd]
        by_cases hkj : k = j
        · subst hkj
          rw [splitBitsEquiv_symm_of_mem {k} h _ (Finset.mem_singleton_self k)]
          simp [eCompl, extTc]
        · have hkn : k ∉ ({j} : Finset V) := by simp [hkj]
          rw [splitBitsEquiv_symm_of_notMem {j} h _ hkn]
          simp [eCompl, extTc, eRest, hk, hkj]
    have hterm :
        (∑ rS : {k // k ∈ S} → Bool, ∑ rT : {k // k ∈ Sᶜ \ {j}} → Bool,
            Cslib.Quantum.pureState ψ ((splitBitsEquiv {j}).symm (g, eRest.symm (rS, rT)))
              ((splitBitsEquiv {j}).symm (g', eRest.symm (rS, rT)))) =
          (∑ rS : {k // k ∈ S} → Bool, φS.ofLp rS * star (φS.ofLp rS)) *
            ∑ rT : {k // k ∈ Sᶜ \ {j}} → Bool,
              φTc.ofLp (extTc (g ⟨j, by simp⟩) rT) *
                star (φTc.ofLp (extTc (g' ⟨j, by simp⟩) rT)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun rS _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun rT _ ↦ ?_
      simp only [Cslib.Quantum.pureState_apply, hψ_entry, hsplit, φTc, star_mul]
      ring
    rw [hterm, hsumS, one_mul]
    exact sum_sub_single_eq_filter j (Finset.mem_compl.mpr hj) _ _ φTc
  have hredIJ :
      reducedStateLeft {i, j} (Cslib.Quantum.pureState ψ) =
        P * (reducedStateLeft {i} (Cslib.Quantum.pureState ψ) ⊗ₖ
          reducedStateLeft {j} (Cslib.Quantum.pureState ψ)) * Pᴴ := by
    ext x x'
    have hPmul :
        (P * (reducedStateLeft {i} (Cslib.Quantum.pureState ψ) ⊗ₖ
          reducedStateLeft {j} (Cslib.Quantum.pureState ψ)) * Pᴴ) x x' =
          reducedStateLeft {i} (Cslib.Quantum.pureState ψ) (eIJ x).1 (eIJ x').1 *
            reducedStateLeft {j} (Cslib.Quantum.pureState ψ) (eIJ x).2 (eIJ x').2 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (eIJ x') (fun w _ hw ↦ by
        simp [P, conjTranspose_apply, hw.symm]) (by simp)]
      rw [Matrix.mul_apply, Finset.sum_eq_single (eIJ x) (fun w _ hw ↦ by
        simp [P, hw.symm]) (by simp)]
      simp [P, conjTranspose_apply, Matrix.kroneckerMap_apply]
    rw [hPmul, hredI, hredJ, reducedStateLeft_apply]
    let eRest : ({k // k ∉ ({i, j} : Finset V)} → Bool) ≃
        ({k // k ∈ S \ {i}} → Bool) × ({k // k ∈ Sᶜ \ {j}} → Bool) :=
      { toFun := fun r ↦
          (fun ⟨k, hk⟩ ↦ r ⟨k, by
            intro hmem
            rcases Finset.mem_insert.mp hmem with rfl | hmem'
            · exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_singleton_self _)
            · exact hj (Finset.mem_singleton.mp hmem' ▸ (Finset.mem_sdiff.mp hk).1)⟩,
           fun ⟨k, hk⟩ ↦ r ⟨k, by
            intro hmem
            rcases Finset.mem_insert.mp hmem with rfl | hmem'
            · exact Finset.mem_compl.mp (Finset.mem_sdiff.mp hk).1 hi
            · exact (Finset.mem_sdiff.mp hk).2 hmem'⟩)
        invFun := fun ⟨rS, rT⟩ ⟨k, hk⟩ ↦
          if hkS : k ∈ S then
            rS ⟨k, Finset.mem_sdiff.mpr ⟨hkS, fun h ↦
              hk (Finset.mem_singleton.mp h ▸ Finset.mem_insert_self i {j})⟩⟩
          else
            rT ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hkS, fun h ↦
              hk (Finset.mem_insert_of_mem h)⟩⟩
        left_inv := fun r ↦ by ext ⟨k, hk⟩; by_cases hkS : k ∈ S <;> simp [hkS]
        right_inv := fun ⟨rS, rT⟩ ↦ by
          ext ⟨k, hk⟩
          · simp [(Finset.mem_sdiff.mp hk).1]
          · have hkS : k ∉ S := Finset.mem_compl.mp (Finset.mem_sdiff.mp hk).1
            simp [hkS] }
    rw [← Fintype.sum_equiv eRest.symm _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    have hsplit : ∀ (y : {k // k ∈ ({i, j} : Finset V)} → Bool) rS rT,
        (splitBitsEquiv S) ((splitBitsEquiv {i, j}).symm (y, eRest.symm (rS, rT))) =
          (extS (y ⟨i, by simp⟩) rS, eCompl (extTc (y ⟨j, by simp⟩) rT)) := fun y rS rT ↦ by
      ext ⟨k, hk⟩
      · rw [splitBitsEquiv_fst]
        by_cases hki : k = i
        · subst hki
          rw [splitBitsEquiv_symm_of_mem {k, j} y _ (by simp)]
          simp [extS]
        · have hkij : k ∉ ({i, j} : Finset V) := by
            intro hmem
            rcases Finset.mem_insert.mp hmem with rfl | hmem'
            · exact hki rfl
            · exact hj (Finset.mem_singleton.mp hmem' ▸ hk)
          rw [splitBitsEquiv_symm_of_notMem {i, j} y _ hkij]
          simp [extS, eRest, hk, hki]
      · rw [splitBitsEquiv_snd]
        by_cases hkj : k = j
        · subst hkj
          rw [splitBitsEquiv_symm_of_mem {i, k} y _ (by simp)]
          simp [eCompl, extTc]
        · have hkij : k ∉ ({i, j} : Finset V) := by
            intro hmem
            rcases Finset.mem_insert.mp hmem with rfl | hmem'
            · exact hk hi
            · exact hkj (Finset.mem_singleton.mp hmem')
          rw [splitBitsEquiv_symm_of_notMem {i, j} y _ hkij]
          simp [eCompl, extTc, eRest, hk, hkj]
    have hterm :
        (∑ rS : {k // k ∈ S \ {i}} → Bool, ∑ rT : {k // k ∈ Sᶜ \ {j}} → Bool,
            Cslib.Quantum.pureState ψ ((splitBitsEquiv {i, j}).symm (x, eRest.symm (rS, rT)))
              ((splitBitsEquiv {i, j}).symm (x', eRest.symm (rS, rT)))) =
          (∑ rS : {k // k ∈ S \ {i}} → Bool,
              φS.ofLp (extS (x ⟨i, by simp⟩) rS) * star (φS.ofLp (extS (x' ⟨i, by simp⟩) rS))) *
            (∑ rT : {k // k ∈ Sᶜ \ {j}} → Bool,
              φTc.ofLp (extTc (x ⟨j, by simp⟩) rT) *
                star (φTc.ofLp (extTc (x' ⟨j, by simp⟩) rT))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun rS _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun rT _ ↦ ?_
      simp only [Cslib.Quantum.pureState_apply, hψ_entry, hsplit, φTc, star_mul]
      ring
    rw [hterm]
    exact congrArg₂ (· * ·)
      (sum_sub_single_eq_filter i hi _ _ φS)
      (sum_sub_single_eq_filter j (Finset.mem_compl.mpr hj) _ _ φTc)
  rw [pairwiseMutualInfo, hredIJ,
    Cslib.Quantum.vonNeumannEntropy_conj_isometry hP_iso
      (hρi.posSemidef.kronecker hρj.posSemidef).isHermitian,
    Cslib.Quantum.vonNeumannEntropy_kronecker hρi hρj]
  ring

/-- The 4-qubit linear cluster state `|G_{P_4}⟩` with amplitudes
`(1/4) (-1)^{z_0 z_1 + z_1 z_2 + z_2 z_3}` (Section 4.2 counterexample). -/
noncomputable def p4ClusterState : EuclideanSpace ℂ (Fin 4 → Bool) :=
  WithLp.toLp 2 fun z ↦
    (4 : ℂ)⁻¹ * (Cslib.BitString.signVal ((z 0 && z 1) ^^ (z 1 && z 2) ^^ (z 2 && z 3)) : ℂ)

/-- The 4-qubit linear cluster state is normalized. -/
theorem norm_p4ClusterState : ‖p4ClusterState‖ = 1 := by
  have hsq : ‖p4ClusterState‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ z : Fin 4 → Bool, ‖p4ClusterState.ofLp z‖ ^ 2 = 1 / 16 := fun z ↦ by
      simp only [p4ClusterState, norm_mul, norm_inv, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, Cslib.BitString.abs_signVal, mul_one]
      norm_num
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  nlinarith [norm_nonneg p4ClusterState]

/-- Helper expanding a sum over `Fin 4 → Bool` into 4 nested Boolean sums. -/
private theorem sum_fin4_bool (f : (Fin 4 → Bool) → ℂ) :
    (∑ z : Fin 4 → Bool, f z) =
      ∑ x0 : Bool, ∑ x1 : Bool, ∑ x2 : Bool, ∑ x3 : Bool, f ![x0, x1, x2, x3] := by
  let e4 : (Bool × Bool × Bool × Bool) ≃ (Fin 4 → Bool) :=
    { toFun := fun ⟨x0, x1, x2, x3⟩ ↦ ![x0, x1, x2, x3]
      invFun := fun z ↦ (z 0, z 1, z 2, z 3)
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun z ↦ by ext k; fin_cases k <;> rfl }
  rw [← Fintype.sum_equiv e4 _ _ (fun _ ↦ rfl)]
  simp [e4, Fintype.sum_prod_type]

/-- Helper evaluating a single-qubit marginal of `p4ClusterState` to `(1/2) I_2`. -/
private theorem p4ClusterState_marginal1 (q : Fin 4) :
    reducedStateLeft {q} (Cslib.Quantum.pureState p4ClusterState) =
      ((Fintype.card ({k // k ∈ ({q} : Finset (Fin 4))} → Bool) : ℂ)⁻¹) • 1 := by
  ext f g
  rw [reducedStateLeft_apply]
  simp only [Cslib.Quantum.pureState_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Finset.card_singleton, pow_one,
    Nat.cast_ofNat]
  have hfg : (f = g) ↔ (f ⟨q, by simp⟩ = g ⟨q, by simp⟩) := by
    constructor
    · intro h; rw [h]
    · intro h; ext ⟨k, hk⟩; have hkq := Finset.mem_singleton.mp hk; subst hkq; exact h
  rw [if_congr hfg rfl rfl]
  have hsum :
      (∑ r : {k // k ∉ ({q} : Finset (Fin 4))} → Bool,
          p4ClusterState.ofLp ((splitBitsEquiv {q}).symm (f, r)) *
            star (p4ClusterState.ofLp ((splitBitsEquiv {q}).symm (g, r)))) =
        ∑ z : Fin 4 → Bool,
          if z q = f ⟨q, by simp⟩ then
            p4ClusterState.ofLp z *
              star (p4ClusterState.ofLp (Function.update z q (g ⟨q, by simp⟩)))
          else 0 := by
    symm
    rw [← Fintype.sum_equiv (splitBitsEquiv {q}).symm _ _ (fun _ ↦ rfl),
      Fintype.sum_prod_type, Finset.sum_eq_single f]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      have h1 : (splitBitsEquiv {q}).symm (f, r) q = f ⟨q, by simp⟩ :=
        splitBitsEquiv_symm_of_mem {q} f r (Finset.mem_singleton_self q)
      have h2 : Function.update ((splitBitsEquiv {q}).symm (f, r)) q (g ⟨q, by simp⟩) =
          (splitBitsEquiv {q}).symm (g, r) := by
        ext k
        by_cases hkq : k = q
        · subst hkq
          rw [Function.update_self,
            splitBitsEquiv_symm_of_mem {k} g r (Finset.mem_singleton_self k)]
        · have hkn : k ∉ ({q} : Finset (Fin 4)) := by simp [hkq]
          rw [Function.update_of_ne hkq, splitBitsEquiv_symm_of_notMem _ _ _ hkn,
            splitBitsEquiv_symm_of_notMem _ _ _ hkn]
      rw [h1, h2]
      simp
    · intro f' _ hf'
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have h1 : (splitBitsEquiv {q}).symm (f', r) q = f' ⟨q, by simp⟩ :=
        splitBitsEquiv_symm_of_mem {q} f' r (Finset.mem_singleton_self q)
      have hne : f' ⟨q, by simp⟩ ≠ f ⟨q, by simp⟩ := fun h ↦
        hf' (by ext ⟨k, hk⟩; have hkq := Finset.mem_singleton.mp hk; subst hkq; exact h)
      rw [h1]
      simp [hne]
    · simp
  rw [hsum, sum_fin4_bool]
  set bf : Bool := f ⟨q, by simp⟩
  set bg : Bool := g ⟨q, by simp⟩
  fin_cases q <;> cases bf <;> cases bg <;>
    simp [p4ClusterState, Cslib.BitString.signVal_false,
      Cslib.BitString.signVal_true] <;> norm_num

/-- Helper rewriting a sum over `α → Bool` as a nested sum over `Bool × Bool` when `|α| = 2`. -/
private theorem sum_card_two {α : Type*} [Fintype α] [DecidableEq α] (a b : α) (hab : a ≠ b)
    (hcard : Fintype.card α = 2) (f : (α → Bool) → ℂ) :
    (∑ x : α → Bool, f x) =
      ∑ x1 : Bool, ∑ x2 : Bool, f (fun k ↦ if k = a then x1 else x2) := by
  have hall : ∀ k : α, k = a ∨ k = b := fun k ↦ by
    have hsub : ({a, b} : Finset α) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_pair hab, hcard]
    have hk : k ∈ ({a, b} : Finset α) := hsub ▸ Finset.mem_univ k
    simpa using hk
  let e : (Bool × Bool) ≃ (α → Bool) :=
    { toFun := fun ⟨x1, x2⟩ k ↦ if k = a then x1 else x2
      invFun := fun g ↦ (g a, g b)
      left_inv := fun ⟨x1, x2⟩ ↦ by ext <;> simp [hab.symm]
      right_inv := fun g ↦ by
        ext k
        rcases hall k with rfl | rfl <;> simp [hab.symm] }
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  rfl

/-- Scalar amplitude of the 4-qubit linear cluster state on bitstring `(x0, x1, x2, x3)`. -/
private noncomputable def p4Amp (x0 x1 x2 x3 : Bool) : ℂ :=
  (4 : ℂ)⁻¹ * (Cslib.BitString.signVal ((x0 && x1) ^^ (x1 && x2) ^^ (x2 && x3)) : ℂ)

private theorem p4_pair_02 (a0 a2 b0 b2 : Bool) :
    (∑ x1 : Bool, ∑ x3 : Bool, p4Amp a0 x1 a2 x3 * star (p4Amp b0 x1 b2 x3)) =
      if a0 = b0 ∧ a2 = b2 then (4 : ℂ)⁻¹ else 0 := by
  cases a0 <;> cases a2 <;> cases b0 <;> cases b2 <;>
    simp [p4Amp, Cslib.BitString.signVal_false, Cslib.BitString.signVal_true] <;> norm_num

private theorem p4_pair_03 (a0 a3 b0 b3 : Bool) :
    (∑ x1 : Bool, ∑ x2 : Bool, p4Amp a0 x1 x2 a3 * star (p4Amp b0 x1 x2 b3)) =
      if a0 = b0 ∧ a3 = b3 then (4 : ℂ)⁻¹ else 0 := by
  cases a0 <;> cases a3 <;> cases b0 <;> cases b3 <;>
    simp [p4Amp, Cslib.BitString.signVal_false, Cslib.BitString.signVal_true] <;> norm_num

private theorem p4_pair_12 (a1 a2 b1 b2 : Bool) :
    (∑ x0 : Bool, ∑ x3 : Bool, p4Amp x0 a1 a2 x3 * star (p4Amp x0 b1 b2 x3)) =
      if a1 = b1 ∧ a2 = b2 then (4 : ℂ)⁻¹ else 0 := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
    simp [p4Amp, Cslib.BitString.signVal_false, Cslib.BitString.signVal_true] <;> norm_num

private theorem p4_pair_13 (a1 a3 b1 b3 : Bool) :
    (∑ x0 : Bool, ∑ x2 : Bool, p4Amp x0 a1 x2 a3 * star (p4Amp x0 b1 x2 b3)) =
      if a1 = b1 ∧ a3 = b3 then (4 : ℂ)⁻¹ else 0 := by
  cases a1 <;> cases a3 <;> cases b1 <;> cases b3 <;>
    simp [p4Amp, Cslib.BitString.signVal_false, Cslib.BitString.signVal_true] <;> norm_num

/-- Helper evaluating a cross-cut two-qubit marginal (`i ∈ {0, 1}, j ∈ {2, 3}`) of
`p4ClusterState` to `(1/4) I_4`. -/
private theorem p4ClusterState_marginal2 {i j : Fin 4}
    (hi : i ∈ ({0, 1} : Finset (Fin 4))) (hj : j ∉ ({0, 1} : Finset (Fin 4))) :
    reducedStateLeft {i, j} (Cslib.Quantum.pureState p4ClusterState) =
      ((Fintype.card ({k // k ∈ ({i, j} : Finset (Fin 4))} → Bool) : ℂ)⁻¹) • 1 := by
  have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
  ext f g
  rw [reducedStateLeft_apply]
  simp only [Cslib.Quantum.pureState_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Finset.card_pair hij]
  have hfg : (f = g) ↔
      (f ⟨i, by simp⟩ = g ⟨i, by simp⟩ ∧ f ⟨j, by simp⟩ = g ⟨j, by simp⟩) := by
    constructor
    · intro h; rw [h]; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      ext ⟨k, hk⟩
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact h1
      · have hkj := Finset.mem_singleton.mp hk'; subst hkj; exact h2
  rw [if_congr hfg rfl rfl]
  have hcast : ((2 ^ 2 : ℕ) : ℂ)⁻¹ *
      (if f ⟨i, by simp⟩ = g ⟨i, by simp⟩ ∧ f ⟨j, by simp⟩ = g ⟨j, by simp⟩
        then (1 : ℂ) else 0) =
      if f ⟨i, by simp⟩ = g ⟨i, by simp⟩ ∧ f ⟨j, by simp⟩ = g ⟨j, by simp⟩
        then (4 : ℂ)⁻¹ else 0 := by
    split_ifs <;> norm_num
  rw [hcast]
  have hi01 : i = 0 ∨ i = 1 := by simpa using hi
  have hj23 : j = 2 ∨ j = 3 := by
    fin_cases j
    · exact (hj (by simp)).elim
    · exact (hj (by simp)).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hcard_not : ∀ A : Finset (Fin 4), A.card = 2 → Fintype.card {k : Fin 4 // k ∉ A} = 2 := by
    intro A hA
    have h1 : Fintype.card {k : Fin 4 // k ∉ A} = Aᶜ.card := by
      rw [← Fintype.card_coe Aᶜ]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl.symm)
    rw [h1, Finset.card_compl, Fintype.card_fin, hA]
  rcases hi01 with rfl | rfl <;> rcases hj23 with rfl | rfl
  · have hc : Fintype.card {k : Fin 4 // k ∉ ({0, 2} : Finset (Fin 4))} = 2 :=
      hcard_not _ (by decide)
    have hne : (⟨1, by decide⟩ : {k : Fin 4 // k ∉ ({0, 2} : Finset (Fin 4))}) ≠
        ⟨3, by decide⟩ := by intro h; exact absurd (congrArg Subtype.val h) (by decide)
    rw [sum_card_two ⟨1, by decide⟩ ⟨3, by decide⟩ hne hc,
      ← p4_pair_02 (f ⟨0, by simp⟩) (f ⟨2, by simp⟩) (g ⟨0, by simp⟩) (g ⟨2, by simp⟩)]
    refine Finset.sum_congr rfl fun x1 _ ↦ Finset.sum_congr rfl fun x3 _ ↦ ?_
    simp only [p4ClusterState, p4Amp,
      splitBitsEquiv_symm_of_mem ({0, 2} : Finset (Fin 4)) _ _ (by decide : (0 : Fin 4) ∈ _),
      splitBitsEquiv_symm_of_mem ({0, 2} : Finset (Fin 4)) _ _ (by decide : (2 : Fin 4) ∈ _),
      splitBitsEquiv_symm_of_notMem ({0, 2} : Finset (Fin 4)) _ _ (by decide : (1 : Fin 4) ∉ _),
      splitBitsEquiv_symm_of_notMem ({0, 2} : Finset (Fin 4)) _ _ (by decide : (3 : Fin 4) ∉ _)]
    simp [hne.symm]
  · have hc : Fintype.card {k : Fin 4 // k ∉ ({0, 3} : Finset (Fin 4))} = 2 :=
      hcard_not _ (by decide)
    have hne : (⟨1, by decide⟩ : {k : Fin 4 // k ∉ ({0, 3} : Finset (Fin 4))}) ≠
        ⟨2, by decide⟩ := by intro h; exact absurd (congrArg Subtype.val h) (by decide)
    rw [sum_card_two ⟨1, by decide⟩ ⟨2, by decide⟩ hne hc,
      ← p4_pair_03 (f ⟨0, by simp⟩) (f ⟨3, by simp⟩) (g ⟨0, by simp⟩) (g ⟨3, by simp⟩)]
    refine Finset.sum_congr rfl fun x1 _ ↦ Finset.sum_congr rfl fun x2 _ ↦ ?_
    simp only [p4ClusterState, p4Amp,
      splitBitsEquiv_symm_of_mem ({0, 3} : Finset (Fin 4)) _ _ (by decide : (0 : Fin 4) ∈ _),
      splitBitsEquiv_symm_of_mem ({0, 3} : Finset (Fin 4)) _ _ (by decide : (3 : Fin 4) ∈ _),
      splitBitsEquiv_symm_of_notMem ({0, 3} : Finset (Fin 4)) _ _ (by decide : (1 : Fin 4) ∉ _),
      splitBitsEquiv_symm_of_notMem ({0, 3} : Finset (Fin 4)) _ _ (by decide : (2 : Fin 4) ∉ _)]
    simp [hne.symm]
  · have hc : Fintype.card {k : Fin 4 // k ∉ ({1, 2} : Finset (Fin 4))} = 2 :=
      hcard_not _ (by decide)
    have hne : (⟨0, by decide⟩ : {k : Fin 4 // k ∉ ({1, 2} : Finset (Fin 4))}) ≠
        ⟨3, by decide⟩ := by intro h; exact absurd (congrArg Subtype.val h) (by decide)
    rw [sum_card_two ⟨0, by decide⟩ ⟨3, by decide⟩ hne hc,
      ← p4_pair_12 (f ⟨1, by simp⟩) (f ⟨2, by simp⟩) (g ⟨1, by simp⟩) (g ⟨2, by simp⟩)]
    refine Finset.sum_congr rfl fun x0 _ ↦ Finset.sum_congr rfl fun x3 _ ↦ ?_
    simp only [p4ClusterState, p4Amp,
      splitBitsEquiv_symm_of_mem ({1, 2} : Finset (Fin 4)) _ _ (by decide : (1 : Fin 4) ∈ _),
      splitBitsEquiv_symm_of_mem ({1, 2} : Finset (Fin 4)) _ _ (by decide : (2 : Fin 4) ∈ _),
      splitBitsEquiv_symm_of_notMem ({1, 2} : Finset (Fin 4)) _ _ (by decide : (0 : Fin 4) ∉ _),
      splitBitsEquiv_symm_of_notMem ({1, 2} : Finset (Fin 4)) _ _ (by decide : (3 : Fin 4) ∉ _)]
    simp [hne.symm]
  · have hc : Fintype.card {k : Fin 4 // k ∉ ({1, 3} : Finset (Fin 4))} = 2 :=
      hcard_not _ (by decide)
    have hne : (⟨0, by decide⟩ : {k : Fin 4 // k ∉ ({1, 3} : Finset (Fin 4))}) ≠
        ⟨2, by decide⟩ := by intro h; exact absurd (congrArg Subtype.val h) (by decide)
    rw [sum_card_two ⟨0, by decide⟩ ⟨2, by decide⟩ hne hc,
      ← p4_pair_13 (f ⟨1, by simp⟩) (f ⟨3, by simp⟩) (g ⟨1, by simp⟩) (g ⟨3, by simp⟩)]
    refine Finset.sum_congr rfl fun x0 _ ↦ Finset.sum_congr rfl fun x2 _ ↦ ?_
    simp only [p4ClusterState, p4Amp,
      splitBitsEquiv_symm_of_mem ({1, 3} : Finset (Fin 4)) _ _ (by decide : (1 : Fin 4) ∈ _),
      splitBitsEquiv_symm_of_mem ({1, 3} : Finset (Fin 4)) _ _ (by decide : (3 : Fin 4) ∈ _),
      splitBitsEquiv_symm_of_notMem ({1, 3} : Finset (Fin 4)) _ _ (by decide : (0 : Fin 4) ∉ _),
      splitBitsEquiv_symm_of_notMem ({1, 3} : Finset (Fin 4)) _ _ (by decide : (2 : Fin 4) ∉ _)]
    simp [hne.symm]

/-- **Counterexample to the Converse Claimed in Section 4.2 (`main.tex:567`)**: For the 4-qubit
linear cluster state `p4ClusterState` and bipartition `S = {0, 1}`, every cross-cut pairwise
mutual information vanishes (`I(i:j) = 0` for all `i ∈ S, j ∉ S`), yet the state is entangled
across `(S, Sᶜ)` (its reduced purity is `1/2 ≠ 1`, so it does not factorize as `φ_S ⊗ φ_T`). -/
theorem pairwiseMutualInfo_zero_not_prodState_counterexample :
    let S : Finset (Fin 4) := {0, 1}
    let ρ := Cslib.Quantum.pureState p4ClusterState
    ‖p4ClusterState‖ = 1 ∧
      (∀ i ∈ S, ∀ j ∉ S, pairwiseMutualInfo ρ i j = 0) ∧
      (reducedStateLeft S ρ * reducedStateLeft S ρ).trace.re = 1 / 2 ∧
      ¬ ∃ (φS : EuclideanSpace ℂ ({i // i ∈ S} → Bool))
          (φT : EuclideanSpace ℂ ({j // j ∉ S} → Bool)),
        ‖φS‖ = 1 ∧ ‖φT‖ = 1 ∧ bipartiteVec S p4ClusterState = Cslib.Quantum.prodState φS φT := by
  intro S ρ
  have hnorm : ‖p4ClusterState‖ = 1 := norm_p4ClusterState
  have hMI0 : ∀ i ∈ S, ∀ j ∉ S, pairwiseMutualInfo ρ i j = 0 := by
    intro i hi j hj
    have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
    rw [pairwiseMutualInfo, p4ClusterState_marginal1 i, p4ClusterState_marginal1 j,
      p4ClusterState_marginal2 hi hj,
      Cslib.Quantum.vonNeumannEntropy_maximallyMixed,
      Cslib.Quantum.vonNeumannEntropy_maximallyMixed,
      Cslib.Quantum.vonNeumannEntropy_maximallyMixed]
    have hcard1 : ∀ q : Fin 4, Fintype.card ({k // k ∈ ({q} : Finset (Fin 4))} → Bool) = 2 :=
      fun q ↦ by simp
    have hcard2 : Fintype.card ({k // k ∈ ({i, j} : Finset (Fin 4))} → Bool) = 4 := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Finset.card_pair hij]
      norm_num
    rw [hcard1 i, hcard1 j, hcard2]
    have h2 : Real.logb 2 (2 : ℕ) = 1 := by simp
    have h4 : Real.logb 2 (4 : ℕ) = 2 := by
      have : ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      norm_num
    rw [h2, h4]
    ring
  have hpurity : (reducedStateLeft S ρ * reducedStateLeft S ρ).trace.re = 1 / 2 := by
    have hcardT : Fintype.card {j : Fin 4 // j ∉ S} = 2 := by
      have h : Fintype.card {j : Fin 4 // j ∉ S} = Sᶜ.card := by
        rw [← Fintype.card_coe Sᶜ]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl.symm)
      rw [h]
      decide
    have h23 : (⟨2, by simp [S]⟩ : {j : Fin 4 // j ∉ S}) ≠ ⟨3, by simp [S]⟩ := by
      intro h; exact absurd (congrArg Subtype.val h) (by decide)
    have hEntry : ∀ f g : {i // i ∈ S} → Bool,
        reducedStateLeft S ρ f g =
          (1 / 4 : ℂ) *
            (Cslib.BitString.signVal (f ⟨0, by simp [S]⟩ && f ⟨1, by simp [S]⟩) : ℂ) *
            (Cslib.BitString.signVal (g ⟨0, by simp [S]⟩ && g ⟨1, by simp [S]⟩) : ℂ) *
            if f ⟨1, by simp [S]⟩ = g ⟨1, by simp [S]⟩ then 1 else 0 := by
      intro f g
      rw [reducedStateLeft_apply]
      simp only [ρ, Cslib.Quantum.pureState_apply]
      rw [sum_card_two (⟨2, by simp [S]⟩ : {j : Fin 4 // j ∉ S}) ⟨3, by simp [S]⟩ h23 hcardT]
      cases hf0 : f ⟨0, by simp [S]⟩ <;> cases hf1 : f ⟨1, by simp [S]⟩ <;>
        cases hg0 : g ⟨0, by simp [S]⟩ <;> cases hg1 : g ⟨1, by simp [S]⟩ <;>
        simp [p4ClusterState, splitBitsEquiv_symm_of_mem, splitBitsEquiv_symm_of_notMem, S,
          hf0, hf1, hg0, hg1, Cslib.BitString.signVal_false, Cslib.BitString.signVal_true] <;>
        norm_num
    have hcardS : Fintype.card {i : Fin 4 // i ∈ S} = 2 := by decide
    have h01 : (⟨0, by simp [S]⟩ : {i : Fin 4 // i ∈ S}) ≠ ⟨1, by simp [S]⟩ := by
      intro h; exact absurd (congrArg Subtype.val h) (by decide)
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, hEntry]
    rw [sum_card_two (⟨0, by simp [S]⟩ : {i : Fin 4 // i ∈ S}) ⟨1, by simp [S]⟩ h01 hcardS]
    simp_rw [sum_card_two (⟨0, by simp [S]⟩ : {i : Fin 4 // i ∈ S}) ⟨1, by simp [S]⟩ h01 hcardS]
    simp [Cslib.BitString.signVal_false, Cslib.BitString.signVal_true]
    norm_num
  have hnotprod :
      ¬ ∃ (φS : EuclideanSpace ℂ ({i // i ∈ S} → Bool))
          (φT : EuclideanSpace ℂ ({j // j ∉ S} → Bool)),
        ‖φS‖ = 1 ∧ ‖φT‖ = 1 ∧ bipartiteVec S p4ClusterState = Cslib.Quantum.prodState φS φT := by
    intro h
    have hnormB : ‖bipartiteVec S p4ClusterState‖ = 1 := by
      rw [norm_bipartiteVec, hnorm]
    have hp1 := (purity_eq_one_iff_exists_prodState (bipartiteVec S p4ClusterState) hnormB).mpr h
    rw [← bipartiteMatrix_pureState S p4ClusterState, ← reducedStateLeft_eq S ρ] at hp1
    linarith
  exact ⟨hnorm, hMI0, hpurity, hnotprod⟩

end PairwiseMI

end Papers.arxiv_2606_23727
