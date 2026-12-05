module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Claudet, "The 27-qubit
   Counterexample to the LU-LC Conjecture is Minimal", arXiv:2603.25219,
   https://arxiv.org/abs/2603.25219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25219.SingleQubitClifford

import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Van den Nest's Local Clifford Equivalence Theorems for Stabilizer and Graph States

This module proves the two foundational theorems of Van den Nest, Dehaene, and De Moor (2004)
(`van2004graphical`) connecting stabilizer states, graph states, local Clifford equivalence, and
local complementations:

* **Theorem 1 (`exists_lcEquiv_graphState`)**: every pure stabilizer state is LC-equivalent to a
  graph state.
* **Theorem 2 (`lcEquiv_graphState_iff_lcRelated`)**: two graph states are LC-equivalent if and
  only if their underlying graphs are related by a sequence of local complementations.

It also exports the reusable diagonal-Clifford reduction
`stabilizerState_to_graphState_of_ker_piX_eq_bot`, used both for Theorem 1 and for the
diagonal-equivalence graph normal form in `DiagonalNormalForm.lean`.
-/

public section

noncomputable section

open Complex Matrix Finset
open InformationTheory.Coding
open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2603_25219

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma zmod2_add_self : (1 : ZMod 2) + 1 = 0 := by decide

private lemma val_one_zmod2 : (1 : ZMod 2).val = 1 := by decide

private lemma sum_zmod_two {α : Type*} [AddCommMonoid α] (f : ZMod 2 → α) :
    ∑ x : ZMod 2, f x = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]

private lemma pauliOp_toLin_tensorLin_eq_of_conj (U : V → Matrix.unitaryGroup (ZMod 2) ℂ)
    (P Q : PauliOp V)
    (hM : tensorMatrix (fun v ↦ (U v : Matrix (ZMod 2) (ZMod 2) ℂ)) * P.toMatrix *
        (tensorMatrix fun v ↦ (U v : Matrix (ZMod 2) (ZMod 2) ℂ))ᴴ = Q.toMatrix)
    (ψ : QubitHilbert V) :
    Q.toLin (tensorLin U ψ) = tensorLin U (P.toLin ψ) := by
  have hcomm : Q.toMatrix * tensorMatrix (fun v ↦ (U v : Matrix (ZMod 2) (ZMod 2) ℂ)) =
      tensorMatrix (fun v ↦ (U v : Matrix (ZMod 2) (ZMod 2) ℂ)) * P.toMatrix := by
    rw [← hM, Matrix.mul_assoc, tensorMatrix_conjTranspose_mul_self U, Matrix.mul_one]
  have hU_vec : ∀ v : QubitHilbert V,
      (tensorLin U v).ofLp =
        (tensorMatrix fun q ↦ (U q : Matrix (ZMod 2) (ZMod 2) ℂ)) *ᵥ v.ofLp := fun v ↦
    funext fun y ↦ by
      rw [tensorLin_ofLp]
      change (∑ x, (∏ q, (U q : Matrix (ZMod 2) (ZMod 2) ℂ) (y q) (x q)) * v.ofLp x) =
        ∑ x, tensorMatrix (fun q ↦ (U q : Matrix (ZMod 2) (ZMod 2) ℂ)) y x * v.ofLp x
      exact Finset.sum_congr rfl fun x _ ↦ by rw [tensorMatrix_apply]
  ext y
  have hL : (Q.toLin (tensorLin U ψ)).ofLp y =
      ((Q.toMatrix * tensorMatrix fun q ↦ (U q : Matrix (ZMod 2) (ZMod 2) ℂ)) *ᵥ ψ.ofLp) y := by
    rw [PauliOp.toLin_def]
    change (Q.toMatrix *ᵥ (tensorLin U ψ).ofLp) y = _
    rw [hU_vec ψ, Matrix.mulVec_mulVec]
  have hR : (tensorLin U (P.toLin ψ)).ofLp y =
      (((tensorMatrix fun q ↦ (U q : Matrix (ZMod 2) (ZMod 2) ℂ)) * P.toMatrix) *ᵥ ψ.ofLp) y := by
    rw [hU_vec (P.toLin ψ), PauliOp.toLin_def]
    change ((tensorMatrix fun q ↦ (U q : Matrix (ZMod 2) (ZMod 2) ℂ)) *ᵥ
      (P.toMatrix *ᵥ ψ.ofLp)) y = _
    rw [Matrix.mulVec_mulVec]
  rw [hL, hR, hcomm]

/-! ### 1. Diagonal Clifford reduction once `ker(π_X) = ⊥` -/

/-- If a maximal stabilizer code `C` has trivial pure-`Z` kernel (`P.xVec = 0 → P = 1`), then
diagonal Clifford rotations `zRot (k_v * π/2)` map any unit code vector `ψ` (up to global phase)
to the graph state `graphState G` of the graph `G` read off from the off-diagonal entries of the
unique `X`-standard generator matrix of `C`. Moreover, `k u = 0` at every vertex `u` whose standard
generator has `zVec u = 0` and `phase = 0`. -/
theorem stabilizerState_to_graphState_of_ker_piX_eq_bot (C : StabilizerCode V)
    (hmax : C.numLogicalQubits = 0) {ψ : QubitHilbert V}
    (hψ_norm : ‖ψ‖ = 1) (hψ_mem : ψ ∈ C.codeSubspace)
    (hker : ∀ P ∈ C.stabilizer, P.xVec = 0 → P = 1) :
    ∃ (G : SimpleGraph V) (k : V → ℤ) (φ : ℝ),
      (∀ u w : V, G.Adj u w ↔
        u ≠ w ∧ ∀ P ∈ C.stabilizer, P.xVec = Pi.single u 1 → P.zVec w = 1) ∧
      (∀ u : V, (∀ P ∈ C.stabilizer, P.xVec = Pi.single u 1 → P.zVec u = 0 ∧ P.phase = 0) →
        k u = 0) ∧
      Complex.exp (Complex.I * φ) •
        tensorLin (fun v ↦ zRot ((k v : ℝ) * (Real.pi / 2))) ψ = graphState G := by
  classical
  let πX : C.symplecticSubspace →ₗ[ZMod 2] (V → ZMod 2) :=
    { toFun := fun v q ↦ (v.1 q).1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hπX_inj : Function.Injective πX := by
    intro u v huv
    apply Subtype.ext
    obtain ⟨P, hP, hPeq⟩ := StabilizerCode.mem_symplecticSubspace_iff.mp
      (C.symplecticSubspace.sub_mem u.2 v.2)
    have hx0 : P.xVec = 0 := funext fun q ↦ by
      have h1 : P.xVec q = (u.1 q).1 - (v.1 q).1 := by
        simpa [PauliOp.symplecticVec_apply] using congrArg Prod.fst (congrFun hPeq q)
      have hq : (u.1 q).1 = (v.1 q).1 := congrFun huv q
      rw [h1, hq, sub_self]; rfl
    rw [hker P hP hx0, PauliOp.symplecticVec_one] at hPeq
    exact sub_eq_zero.mp hPeq.symm
  have hdim : Module.finrank (ZMod 2) C.symplecticSubspace = Fintype.card V := by
    have hle := C.finrank_symplecticSubspace_le_card
    rw [StabilizerCode.numLogicalQubits_def] at hmax
    omega
  have hπX_bij : Function.Bijective πX := by
    have hfin : Module.finrank (ZMod 2) C.symplecticSubspace =
        Module.finrank (ZMod 2) (V → ZMod 2) := by
      rw [hdim, Module.finrank_pi]
    exact ⟨hπX_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hπX_inj⟩
  let eX := LinearEquiv.ofBijective πX hπX_bij
  let genV : V → C.symplecticSubspace := fun u ↦ eX.symm (Pi.single u 1)
  have hgenV_x : ∀ u w : V, ((genV u).1 w).1 = if w = u then 1 else 0 := fun u w ↦ by
    have h := congrFun (eX.apply_symm_apply (Pi.single u (1 : ZMod 2))) w
    change ((genV u).1 w).1 = (Pi.single u (1 : ZMod 2) : V → ZMod 2) w at h
    rwa [Pi.single_apply] at h
  let B : V → V → ZMod 2 := fun u w ↦ ((genV u).1 w).2
  have hB_symm : ∀ u w : V, B u w = B w u := fun u w ↦ by
    have hiso := C.symplecticSubspace_le_orthogonal (genV u).2 (genV w).1 (genV w).2
    rw [PauliOp.symplecticBilin_apply, PauliOp.symplecticInner_def] at hiso
    have hsum : (∑ q : V, (((genV w).1 q).1 * ((genV u).1 q).2 +
        ((genV w).1 q).2 * ((genV u).1 q).1)) = B u w + B w u := by
      simp_rw [hgenV_x]
      rw [Finset.sum_add_distrib]
      have h1 : (∑ q : V, (if q = w then (1 : ZMod 2) else 0) * ((genV u).1 q).2) = B u w := by
        rw [Finset.sum_eq_single w]
        · simp [B]
        · intro q _ hq; simp [hq]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have h2 : (∑ q : V, ((genV w).1 q).2 * (if q = u then (1 : ZMod 2) else 0)) = B w u := by
        rw [Finset.sum_eq_single u]
        · simp [B]
        · intro q _ hq; simp [hq]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h1, h2]
    rw [hsum] at hiso
    exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ hiso
  have hP_ex : ∀ u : V, ∃ P ∈ C.stabilizer, P.symplecticVec = (genV u).1 :=
    fun u ↦ StabilizerCode.mem_symplecticSubspace_iff.mp (genV u).2
  choose P₁ hP₁_mem hP₁_symp using hP_ex
  have hP₁_x : ∀ u q, (P₁ u).xVec q = if q = u then 1 else 0 := fun u q ↦ by
    have := congrArg Prod.fst (congrFun (hP₁_symp u) q)
    simpa [PauliOp.symplecticVec_apply, hgenV_x] using this
  have hP₁_z : ∀ u q, (P₁ u).zVec q = B u q := fun u q ↦ by
    have := congrArg Prod.snd (congrFun (hP₁_symp u) q)
    simpa [PauliOp.symplecticVec_apply, B] using this
  have hP₁_x_eq : ∀ u, (P₁ u).xVec = Pi.single u 1 := fun u ↦
    funext fun q ↦ by simp [hP₁_x u q, Pi.single_apply]
  have hP₁_unique : ∀ u P, P ∈ C.stabilizer → P.xVec = Pi.single u 1 → P = P₁ u := by
    intro u P hP hPx
    have hmul : P * (P₁ u)⁻¹ ∈ C.stabilizer :=
      C.stabilizer.mul_mem hP (C.stabilizer.inv_mem (hP₁_mem u))
    have hx0 : (P * (P₁ u)⁻¹).xVec = 0 := funext fun q ↦ by
      rw [PauliOp.xVec_mul, PauliOp.xVec_inv, Pi.add_apply, hPx, hP₁_x_eq u]
      exact (by decide : ∀ t : ZMod 2, t + t = 0) _
    exact mul_inv_eq_one.mp (hker _ hmul hx0)
  let G : SimpleGraph V :=
    { Adj := fun u w ↦ u ≠ w ∧ B u w = 1
      symm := ⟨fun u w ⟨hne, h1⟩ ↦ ⟨hne.symm, hB_symm u w ▸ h1⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  let U₂ : V → Matrix.unitaryGroup (ZMod 2) ℂ := fun v ↦
    if B v v = 1 then zRot (Real.pi / 2) else 1
  let U₂_mat := tensorMatrix fun v ↦ (U₂ v : Matrix (ZMod 2) (ZMod 2) ℂ)
  have hU₂_conj : ∀ u : V, ∃ s : ZMod 2,
      (B u u = 0 → (P₁ u).phase = 0 → s = 0) ∧
      U₂_mat * (P₁ u).toMatrix * U₂_matᴴ =
        ((-1 : ℂ) ^ s.val) • (graphStabilizerGen G u).toMatrix := by
    intro u
    have hP₁_sq : P₁ u * P₁ u = 1 := StabilizerCode.mul_self_eq_one (hP₁_mem u)
    have hsum_xz : ∑ q : V, (((P₁ u).xVec q * (P₁ u).zVec q).val : ZMod 4) =
        ((B u u).val : ZMod 4) := by
      rw [Finset.sum_eq_single u]
      · simp [hP₁_x, hP₁_z]
      · intro q _ hq; simp [hP₁_x, hq]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hph_cond : (P₁ u).phase - ((B u u).val : ZMod 4) = 0 ∨
        (P₁ u).phase - ((B u u).val : ZMod 4) = 2 := by
      have hsq_ph := congrArg PauliOp.phase hP₁_sq
      rw [PauliOp.phase_mul, PauliOp.phase_one] at hsq_ph
      have hzx : (∑ q : V, (P₁ u).zVec q * (P₁ u).xVec q) = B u u := by
        rw [Finset.sum_eq_single u]
        · simp [hP₁_x, hP₁_z]
        · intro q _ hq; simp [hP₁_x, hq]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hzx] at hsq_ph
      revert hsq_ph
      generalize (P₁ u).phase = p; generalize B u u = b
      revert p b; decide
    have hloc_eq : ∀ q : V,
        (U₂ q : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 ((P₁ u).xVec q) ((P₁ u).zVec q) *
          (U₂ q : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ =
        (if q = u ∧ B u u = 1 then (-1 : ℂ) else 1) •
          pauli1 ((graphStabilizerGen G u).xVec q) ((graphStabilizerGen G u).zVec q) := by
      intro q
      rw [hP₁_x u q, hP₁_z u q, graphStabilizerGen_xVec, graphStabilizerGen_zVec]
      by_cases hqu : q = u
      · subst hqu
        simp only [↓reduceIte, Pi.single_eq_same, G.loopless.irrefl, true_and]
        by_cases hbu : B q q = 1
        · simp only [U₂, hbu, ↓reduceIte]
          exact sGate_conj_pauli1_Y
        · have hbu0 : B q q = 0 := (zmod2_cases (B q q)).resolve_right hbu
          simp [U₂, hbu0]
      · simp only [hqu, ↓reduceIte, Pi.single_eq_of_ne hqu, false_and, one_smul]
        have hadj_iff : G.Adj u q ↔ B u q = 1 := by simp [G, Ne.symm hqu]
        have hbz : (if G.Adj u q then (1 : ZMod 2) else 0) = B u q := by
          by_cases h : G.Adj u q
          · rw [ite_eq_left h, hadj_iff.mp h]
          · rw [ite_eq_right h, (zmod2_cases (B u q)).resolve_right (mt hadj_iff.mpr h)]
        rw [hbz]
        by_cases hbq : B q q = 1
        · simp only [U₂, hbq, ↓reduceIte]
          rcases zmod2_cases (B u q) with h0 | h1
          · rw [h0, pauli1_zero_zero, Matrix.mul_one]
            exact Matrix.mem_unitaryGroup_iff.mp (zRot (Real.pi / 2)).2
          · rw [h1, sGate_conj_pauli1.2]
        · simp [U₂, hbq]
    have hgen_sum : ∑ q : V, (((graphStabilizerGen G u).xVec q *
        (graphStabilizerGen G u).zVec q).val : ZMod 4) = 0 := by
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      rw [graphStabilizerGen_xVec, graphStabilizerGen_zVec]
      by_cases hqu : q = u
      · subst hqu; simp
      · simp [Pi.single_eq_of_ne hqu]
    have hmat_calc :
        U₂_mat * (P₁ u).toMatrix * U₂_matᴴ =
          (Complex.I ^ ((P₁ u).phase - ((B u u).val : ZMod 4)).val *
            (if B u u = 1 then (-1 : ℂ) else 1)) • (graphStabilizerGen G u).toMatrix := by
      rw [pauliOp_toMatrix_eq_tensorMatrix (P₁ u),
        pauliOp_toMatrix_eq_tensorMatrix (graphStabilizerGen G u)]
      rw [hsum_xz, hgen_sum, graphStabilizerGen_phase, sub_zero, ZMod.val_zero, pow_zero, one_smul]
      rw [Matrix.mul_smul, Matrix.smul_mul]
      dsimp only [U₂_mat]
      rw [tensorMatrix_conjTranspose, tensorMatrix_mul, tensorMatrix_mul]
      rw [show (fun v ↦ (U₂ v : Matrix (ZMod 2) (ZMod 2) ℂ) *
          pauli1 ((P₁ u).xVec v) ((P₁ u).zVec v) * (U₂ v : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) =
          fun v ↦ (if v = u ∧ B u u = 1 then (-1 : ℂ) else 1) •
            pauli1 ((graphStabilizerGen G u).xVec v) ((graphStabilizerGen G u).zVec v)
          from funext hloc_eq]
      rw [tensorMatrix_smul_fun, smul_smul]
      congr 1
      rw [Finset.prod_eq_single u]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rcases hph_cond with h0 | h2 <;> by_cases hbu : B u u = 1
    · refine ⟨1, fun hbu0 _ ↦ ((by decide : (0 : ZMod 2) ≠ 1) (hbu0.symm.trans hbu)).elim, ?_⟩
      rw [hmat_calc, h0, hbu]; simp [val_one_zmod2]
    · refine ⟨0, fun _ _ ↦ rfl, ?_⟩
      rw [hmat_calc, h0, ite_eq_right hbu]; simp
    · refine ⟨0, fun _ _ ↦ rfl, ?_⟩
      rw [hmat_calc, h2, hbu]; simp [show (2 : ZMod 4).val = 2 by decide]
    · refine ⟨1, fun hbu0 hph0 ↦ ?_, ?_⟩
      · rw [hph0, hbu0] at h2; exact ((by decide : (0 : ZMod 4) - 0 ≠ 2) h2).elim
      · rw [hmat_calc, h2, ite_eq_right hbu]
        simp [val_one_zmod2, show (2 : ZMod 4).val = 2 by decide]
  choose s₂ hs₂_zero hs₂_mat using hU₂_conj
  let k : V → ℤ := fun v ↦ (if B v v = 1 then 1 else 0) + 2 * (if s₂ v = 1 then 1 else 0)
  let U₃ : V → Matrix.unitaryGroup (ZMod 2) ℂ := fun v ↦ if s₂ v = 1 then zRot Real.pi else 1
  have hU_comb : (fun v ↦ zRot ((k v : ℝ) * (Real.pi / 2))) = fun v ↦ U₃ v * U₂ v := by
    funext v
    simp only [k, U₂, U₃]
    by_cases hbv : B v v = 1 <;> by_cases hsv : s₂ v = 1 <;>
      simp [hbv, hsv, ← zRot_add] <;> congr 1 <;> ring
  let ψ' := tensorLin (fun v ↦ zRot ((k v : ℝ) * (Real.pi / 2))) ψ
  have hψ'_norm : ‖ψ'‖ = 1 := by rw [norm_tensorLin, hψ_norm]
  have hψ'_mem_G : ψ' ∈ (graphStabilizerCode G).codeSubspace := by
    have hψ_P₁ : ∀ u, (P₁ u).toLin ψ = ψ := fun u ↦
      (StabilizerCode.mem_codeSubspace_iff.mp hψ_mem) (P₁ u) (hP₁_mem u)
    have hψ'_gen : ∀ u : V, (graphStabilizerGen G u).toLin ψ' = ψ' := by
      intro u
      have hU₃_conj :
          tensorMatrix (fun v ↦ (U₃ v : Matrix (ZMod 2) (ZMod 2) ℂ)) *
            (graphStabilizerGen G u).toMatrix *
            (tensorMatrix (fun v ↦ (U₃ v : Matrix (ZMod 2) (ZMod 2) ℂ)))ᴴ =
          ((-1 : ℂ) ^ (s₂ u).val) • (graphStabilizerGen G u).toMatrix := by
        have hgen_sum : ∑ q : V, (((graphStabilizerGen G u).xVec q *
            (graphStabilizerGen G u).zVec q).val : ZMod 4) = 0 := by
          refine Finset.sum_eq_zero fun q _ ↦ ?_
          rw [graphStabilizerGen_xVec, graphStabilizerGen_zVec]
          by_cases hqu : q = u
          · subst hqu; simp
          · simp [Pi.single_eq_of_ne hqu]
        rw [pauliOp_toMatrix_eq_tensorMatrix (graphStabilizerGen G u), hgen_sum,
          graphStabilizerGen_phase, sub_zero, ZMod.val_zero, pow_zero, one_smul]
        rw [tensorMatrix_conjTranspose, tensorMatrix_mul, tensorMatrix_mul]
        have hloc3 : ∀ q : V,
            (U₃ q : Matrix (ZMod 2) (ZMod 2) ℂ) *
              pauli1 ((graphStabilizerGen G u).xVec q) ((graphStabilizerGen G u).zVec q) *
              (U₃ q : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ =
            (if q = u ∧ s₂ u = 1 then (-1 : ℂ) else 1) •
              pauli1 ((graphStabilizerGen G u).xVec q) ((graphStabilizerGen G u).zVec q) := by
          intro q
          rw [graphStabilizerGen_xVec, graphStabilizerGen_zVec]
          by_cases hqu : q = u
          · subst hqu
            simp only [Pi.single_eq_same, G.loopless.irrefl, ↓reduceIte, true_and]
            by_cases hs : s₂ q = 1
            · simp only [U₃, hs, ↓reduceIte, zRot_pi_eq_pauli1]
              ext i j
              rw [Matrix.mul_apply, sum_zmod_two, Matrix.mul_apply, sum_zmod_two,
                Matrix.mul_apply, sum_zmod_two, Matrix.smul_apply, smul_eq_mul,
                pauli1_conjTranspose]
              simp only [pauli1_apply]
              rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl <;>
                simp [val_one_zmod2, zmod2_add_self, (by decide : (1 : ZMod 2) ≠ 0)]
            · simp [U₃, hs]
          · simp only [hqu, false_and, ↓reduceIte, one_smul, Pi.single_eq_of_ne hqu]
            by_cases hs : s₂ q = 1
            · simp only [U₃, hs, ↓reduceIte, zRot_pi_eq_pauli1, pauli1_conjTranspose]
              by_cases hadj : G.Adj u q
              · simp [hadj, pauli1_mul_self]
              · simp [hadj, pauli1_mul_self]
            · simp [U₃, hs]
        rw [show (fun q ↦ (U₃ q : Matrix (ZMod 2) (ZMod 2) ℂ) *
            pauli1 ((graphStabilizerGen G u).xVec q) ((graphStabilizerGen G u).zVec q) *
            (U₃ q : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) =
            fun q ↦ (if q = u ∧ s₂ u = 1 then (-1 : ℂ) else 1) •
              pauli1 ((graphStabilizerGen G u).xVec q) ((graphStabilizerGen G u).zVec q)
            from funext hloc3]
        rw [tensorMatrix_smul_fun]
        congr 1
        rw [Finset.prod_eq_single u]
        · rcases zmod2_cases (s₂ u) with h | h <;> simp [h, val_one_zmod2]
        · intro q _ hq; simp [hq]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hM32 :
          tensorMatrix (fun v ↦ ((U₃ v * U₂ v : Matrix.unitaryGroup (ZMod 2) ℂ) :
            Matrix (ZMod 2) (ZMod 2) ℂ)) * (P₁ u).toMatrix *
          (tensorMatrix (fun v ↦ ((U₃ v * U₂ v : Matrix.unitaryGroup (ZMod 2) ℂ) :
            Matrix (ZMod 2) (ZMod 2) ℂ)))ᴴ = (graphStabilizerGen G u).toMatrix := by
        have htm : tensorMatrix (fun v ↦ ((U₃ v * U₂ v : Matrix.unitaryGroup (ZMod 2) ℂ) :
            Matrix (ZMod 2) (ZMod 2) ℂ)) =
            tensorMatrix (fun v ↦ (U₃ v : Matrix (ZMod 2) (ZMod 2) ℂ)) * U₂_mat := by
          rw [tensorMatrix_mul]; rfl
        rw [htm, Matrix.conjTranspose_mul]
        calc tensorMatrix (fun v ↦ (U₃ v : Matrix (ZMod 2) (ZMod 2) ℂ)) * U₂_mat *
              (P₁ u).toMatrix * (U₂_matᴴ *
                (tensorMatrix (fun v ↦ (U₃ v : Matrix (ZMod 2) (ZMod 2) ℂ)))ᴴ)
            = tensorMatrix (fun v ↦ (U₃ v : Matrix (ZMod 2) (ZMod 2) ℂ)) *
                (U₂_mat * (P₁ u).toMatrix * U₂_matᴴ) *
                (tensorMatrix (fun v ↦ (U₃ v : Matrix (ZMod 2) (ZMod 2) ℂ)))ᴴ := by
              simp [Matrix.mul_assoc]
          _ = ((-1 : ℂ) ^ (s₂ u).val) •
                (tensorMatrix (fun v ↦ (U₃ v : Matrix (ZMod 2) (ZMod 2) ℂ)) *
                  (graphStabilizerGen G u).toMatrix *
                  (tensorMatrix (fun v ↦ (U₃ v : Matrix (ZMod 2) (ZMod 2) ℂ)))ᴴ) := by
              rw [hs₂_mat u, Matrix.mul_smul, Matrix.smul_mul]
          _ = (graphStabilizerGen G u).toMatrix := by
              rw [hU₃_conj, smul_smul, ← mul_pow]; norm_num
      have hact := pauliOp_toLin_tensorLin_eq_of_conj (fun v ↦ U₃ v * U₂ v)
        (P₁ u) (graphStabilizerGen G u) hM32 ψ
      rw [hψ_P₁ u, ← hU_comb] at hact
      exact hact
    rw [StabilizerCode.mem_codeSubspace_iff, graphStabilizerCode_stabilizer_eq]
    intro P hP
    refine Subgroup.closure_induction (p := fun P _ ↦ P.toLin ψ' = ψ') ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨u, rfl⟩; exact hψ'_gen u
    · simp [PauliOp.toLin_one]
    · intro P Q _ _ hP' hQ'; rw [PauliOp.toLin_mul, LinearMap.comp_apply, hQ', hP']
    · intro P hPm hP'
      have hPm' : P ∈ (graphStabilizerCode G).stabilizer := by
        rwa [graphStabilizerCode_stabilizer_eq]
      rwa [StabilizerCode.inv_eq_self (C := graphStabilizerCode G) hPm']
  obtain ⟨φ, hφ⟩ := exists_phase_eq_of_mem_maximal_codeSubspace (graphStabilizerCode G)
    (numLogicalQubits_graphStabilizerCode G) hψ'_norm (graphState_norm G) hψ'_mem_G
    (graphState_mem_codeSubspace G)
  refine ⟨G, k, φ, ?_, ?_, hφ⟩
  · intro u w
    constructor
    · rintro ⟨hne, hbuw⟩
      refine ⟨hne, fun P hP hPx ↦ ?_⟩
      rw [hP₁_unique u P hP hPx, hP₁_z u w, hbuw]
    · rintro ⟨hne, hall⟩
      exact ⟨hne, by rw [← hP₁_z u w]; exact hall (P₁ u) (hP₁_mem u) (hP₁_x_eq u)⟩
  · intro u hu
    obtain ⟨hz0, hph0⟩ := hu (P₁ u) (hP₁_mem u) (hP₁_x_eq u)
    rw [hP₁_z u u] at hz0
    have hs0 := hs₂_zero u hz0 hph0
    simp [k, hz0, hs0]

/-! ### 2. Van den Nest (2004) Theorem 1: Stabilizer states are LC-equivalent to graph states -/

/-- Applying Hadamards on a subset of qubits produces a maximal stabilizer code with trivial
pure-`Z` kernel `ker(π_X) = ⊥`. -/
private lemma exists_hadamard_subset_ker_piX_eq_bot (C : StabilizerCode V)
    (hmax : C.numLogicalQubits = 0) :
    ∃ (U : V → Matrix.unitaryGroup (ZMod 2) ℂ) (hU : ∀ v, U v ∈ clifford1),
      ∀ P ∈ (conjStabilizerCode U hU C).stabilizer, P.xVec = 0 → P = 1 := by
  let kerX : StabilizerCode V → Submodule (ZMod 2) (V → ZMod 2 × ZMod 2) := fun D ↦
    D.symplecticSubspace ⊓
      { carrier := {v | ∀ q, (v q).1 = 0}
        add_mem' := fun ha hb q ↦ by simp [ha q, hb q]
        zero_mem' := fun _ ↦ rfl
        smul_mem' := fun c _ ha q ↦ by simp [ha q] }
  suffices hrec : ∀ (k : ℕ) (D : StabilizerCode V), D.numLogicalQubits = 0 →
      Module.finrank (ZMod 2) (kerX D) ≤ k →
      ∃ (U : V → Matrix.unitaryGroup (ZMod 2) ℂ) (hU : ∀ v, U v ∈ clifford1),
        ∀ P ∈ (conjStabilizerCode U hU D).stabilizer, P.xVec = 0 → P = 1 by
    exact hrec (Module.finrank (ZMod 2) (kerX C)) C hmax le_rfl
  intro k
  induction k with
  | zero =>
    intro D _ hk0
    refine ⟨fun _ ↦ 1, fun _ ↦ clifford1.one_mem, ?_⟩
    have hbot : kerX D = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hk0)
    intro P hP hx0
    rw [mem_conjStabilizerCode_stabilizer_iff] at hP
    obtain ⟨Q, hQ, rfl⟩ := hP
    rw [localCliffordConj_one] at hx0 ⊢
    have hQker : Q.symplecticVec ∈ kerX D :=
      ⟨StabilizerCode.mem_symplecticSubspace_iff.mpr ⟨Q, hQ, rfl⟩,
        fun q ↦ by simp [PauliOp.symplecticVec_apply, hx0]⟩
    rw [hbot, Submodule.mem_bot] at hQker
    exact StabilizerCode.eq_one_of_symplecticVec_eq_zero hQ hQker
  | succ k ih =>
    intro D hDmax hk
    by_cases hbot : kerX D = ⊥
    · exact ih D hDmax (by rw [hbot, finrank_bot]; exact Nat.zero_le k)
    · obtain ⟨w, hw, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hexq : ∃ q : V, (w q).2 = 1 := by
        by_contra hall
        push Not at hall
        apply hw_ne; ext q
        · exact hw.2 q
        · exact (zmod2_cases (w q).2).resolve_right (hall q)
      obtain ⟨q, hq⟩ := hexq
      let Hq : V → Matrix.unitaryGroup (ZMod 2) ℂ :=
        fun v ↦ if v ∈ ({q} : Finset V) then hadamard else 1
      have hHq : ∀ v, Hq v ∈ clifford1 := fun v ↦ by
        by_cases hv : v = q
        · subst hv; simp [Hq, hadamard_mem_clifford1]
        · simp [Hq, hv, clifford1.one_mem]
      let D' := conjStabilizerCode Hq hHq D
      have hD'max : D'.numLogicalQubits = 0 := by
        rw [numLogicalQubits_conjStabilizerCode, hDmax]
      let swapQ : (V → ZMod 2 × ZMod 2) →ₗ[ZMod 2] (V → ZMod 2 × ZMod 2) :=
        { toFun := fun v p ↦ if p = q then ((v q).2, (v q).1) else v p
          map_add' := fun u v ↦ by ext p <;> by_cases hp : p = q <;> simp [hp]
          map_smul' := fun c v ↦ by ext p <;> by_cases hp : p = q <;> simp [hp] }
      have hswap_symp : ∀ P : PauliOp V,
          (localCliffordConj Hq hHq P).symplecticVec = swapQ P.symplecticVec := fun P ↦
        funext fun p ↦ by
          have h := localCliffordConj_hadamardOnSet_symplecticVec ({q} : Finset V) P p
          by_cases hp : p = q
          · subst hp; simpa [Hq, swapQ, PauliOp.symplecticVec_apply] using h
          · simpa [Hq, swapQ, hp, PauliOp.symplecticVec_apply] using h
      have hswap_invol : ∀ v, swapQ (swapQ v) = v := fun v ↦ by
        ext p <;> by_cases hp : p = q <;> simp [swapQ, hp]
      have hmap_sub : (kerX D').map swapQ < kerX D := by
        refine lt_of_le_of_ne ?_ ?_
        · rintro u ⟨u', hu', rfl⟩
          obtain ⟨P', hP', hu'eq⟩ := StabilizerCode.mem_symplecticSubspace_iff.mp hu'.1
          rw [mem_conjStabilizerCode_stabilizer_iff] at hP'
          obtain ⟨P, hP, rfl⟩ := hP'
          have hu_eq : swapQ u' = P.symplecticVec := by
            rw [← hu'eq, hswap_symp, hswap_invol]
          have hu_mem : swapQ u' ∈ D.symplecticSubspace :=
            hu_eq ▸ StabilizerCode.mem_symplecticSubspace_iff.mpr ⟨P, hP, rfl⟩
          refine ⟨hu_mem, fun p ↦ ?_⟩
          by_cases hp : p = q
          · subst hp
            have hiso : PauliOp.symplecticInner w (swapQ u') = 0 := by
              have horth := D.symplecticSubspace_le_orthogonal hw.1 (swapQ u') hu_mem
              rw [PauliOp.symplecticBilin_apply, PauliOp.symplecticInner_comm] at horth
              exact horth
            rw [PauliOp.symplecticInner_def] at hiso
            have hsum_q : (∑ r : V, ((w r).1 * (swapQ u' r).2 + (w r).2 * (swapQ u' r).1)) =
                (swapQ u' p).1 := by
              rw [Finset.sum_eq_single p]
              · simp [hw.2 p, hq]
              · intro r _ hr
                have hur : (swapQ u' r).1 = 0 := by
                  have := hu'.2 r; simpa [swapQ, hr] using this
                simp [hw.2 r, hur]
              · intro h; exact (h (Finset.mem_univ _)).elim
            rwa [hsum_q] at hiso
          · have := hu'.2 p; simpa [swapQ, hp] using this
        · intro heq
          have hw_in : w ∈ (kerX D').map swapQ := heq ▸ hw
          obtain ⟨u', hu', hu'w⟩ := hw_in
          have h0 : (u' q).1 = 0 := hu'.2 q
          have h1 : (swapQ u' q).2 = (u' q).1 := by simp [swapQ]
          rw [hu'w, hq] at h1
          exact (by decide : (1 : ZMod 2) ≠ 0) (h1.trans h0)
      have hfin_lt : Module.finrank (ZMod 2) (kerX D') < Module.finrank (ZMod 2) (kerX D) := by
        have hinj : Function.Injective swapQ := Function.LeftInverse.injective hswap_invol
        have hmap_eq : Module.finrank (ZMod 2) ((kerX D').map swapQ) =
            Module.finrank (ZMod 2) (kerX D') := by
          have he := LinearEquiv.ofInjective (swapQ.domRestrict (kerX D'))
            (fun x y h ↦ Subtype.ext (hinj h))
          rw [LinearMap.range_domRestrict] at he
          exact (LinearEquiv.finrank_eq he).symm
        rw [← hmap_eq]
        exact Submodule.finrank_lt_finrank_of_lt hmap_sub
      obtain ⟨U', hU', hker'⟩ := ih D' hD'max (Nat.le_of_lt_succ (lt_of_lt_of_le hfin_lt hk))
      refine ⟨fun v ↦ U' v * Hq v, fun v ↦ clifford1.mul_mem (hU' v) (hHq v), ?_⟩
      intro P hP hx0
      rw [mem_conjStabilizerCode_stabilizer_iff] at hP
      obtain ⟨Q, hQ, rfl⟩ := hP
      rw [localCliffordConj_mul U' Hq hU' hHq] at hx0 ⊢
      exact hker' _ ((mem_conjStabilizerCode_stabilizer_iff _ _ _ _).mpr
        ⟨localCliffordConj Hq hHq Q, (mem_conjStabilizerCode_stabilizer_iff _ _ _ _).mpr
          ⟨Q, hQ, rfl⟩, rfl⟩) hx0

/-- **Van den Nest–Dehaene–De Moor (2004) Theorem 1 (`van2004graphical`)**:
every pure stabilizer state is LC-equivalent to a graph state. -/
theorem exists_lcEquiv_graphState {ψ : QubitHilbert V} (hψ : IsStabilizerState ψ) :
    ∃ G : SimpleGraph V, LCEquiv ψ (graphState G) := by
  rw [isStabilizerState_iff] at hψ
  obtain ⟨hψ_norm, C, hmax, hψ_mem⟩ := hψ
  obtain ⟨U₁, hU₁, hker₁⟩ := exists_hadamard_subset_ker_piX_eq_bot C hmax
  let C₁ := conjStabilizerCode U₁ hU₁ C
  have hmax₁ : C₁.numLogicalQubits = 0 := by rw [numLogicalQubits_conjStabilizerCode, hmax]
  have hψ₁_norm : ‖tensorLin U₁ ψ‖ = 1 := by rw [norm_tensorLin, hψ_norm]
  have hψ₁_mem : tensorLin U₁ ψ ∈ C₁.codeSubspace :=
    (tensorLin_mem_conjStabilizerCode_iff U₁ hU₁ C ψ).mpr hψ_mem
  obtain ⟨G, k, φ, _, _, hφ⟩ :=
    stabilizerState_to_graphState_of_ker_piX_eq_bot C₁ hmax₁ hψ₁_norm hψ₁_mem hker₁
  refine ⟨G, (lcEquiv_iff _ _).mpr ⟨φ, fun v ↦ zRot ((k v : ℝ) * (Real.pi / 2)) * U₁ v,
    fun v ↦ clifford1.mul_mem (zRot_int_mul_pi_div_two_mem_clifford1 (k v)) (hU₁ v), ?_⟩⟩
  have hcomp := LinearMap.congr_fun
    (tensorLin_comp (fun v ↦ zRot ((k v : ℝ) * (Real.pi / 2))) U₁) ψ
  rw [LinearMap.comp_apply] at hcomp
  rwa [hcomp] at hφ

/-! ### 3. Van den Nest (2004) Theorem 2: LC-equivalence of graph states = local complementations -/

private def adjZ2 (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ZMod 2 :=
  if G.Adj u v then 1 else 0

omit [DecidableEq V] in
/-- Induction step of Van den Nest's Theorem 2 (`van2004graphical`):
any local symplectic relation `A_{G₂} (diag a + diag b * A_{G₁}) = diag c + diag d * A_{G₁}`
with invertible `M = diag a + diag b * A_{G₁}` implies `LCRelated G₁ G₂`. -/
private lemma lcRelated_of_symplectic_relation {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (a b c d : V → ZMod 2)
    (hdet : ∀ v, a v * d v + b v * c v = 1)
    (hinj : ∀ x : V → ZMod 2,
      (∀ v, a v * x v + b v * ∑ w : V, adjZ2 G₁ v w * x w = 0) → x = 0)
    (hrel : ∀ x : V → ZMod 2, ∀ v : V,
      c v * x v + d v * ∑ w : V, adjZ2 G₁ v w * x w =
        ∑ w : V, adjZ2 G₂ v w * (a w * x w + b w * ∑ z : V, adjZ2 G₁ w z * x z)) :
    LCRelated G₁ G₂ := by
  classical
  suffices hrec : ∀ (k : ℕ) (G₁ : SimpleGraph V) [DecidableRel G₁.Adj]
      (a b c d : V → ZMod 2),
      (Finset.univ.filter fun v ↦ b v = 1).card ≤ k →
      (∀ v, a v * d v + b v * c v = 1) →
      (∀ x : V → ZMod 2,
        (∀ v, a v * x v + b v * ∑ w : V, adjZ2 G₁ v w * x w = 0) → x = 0) →
      (∀ x : V → ZMod 2, ∀ v : V,
        c v * x v + d v * ∑ w : V, adjZ2 G₁ v w * x w =
          ∑ w : V, adjZ2 G₂ v w * (a w * x w + b w * ∑ z : V, adjZ2 G₁ w z * x z)) →
      LCRelated G₁ G₂ by
    exact hrec (Finset.univ.filter fun v ↦ b v = 1).card G₁ a b c d le_rfl hdet hinj hrel
  have hstep_lc : ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
      [DecidableRel (localComp G u).Adj] (a b c d : V → ZMod 2),
      (∀ v, a v * d v + b v * c v = 1) →
      (∀ x : V → ZMod 2,
        (∀ v, a v * x v + b v * ∑ w : V, adjZ2 G v w * x w = 0) → x = 0) →
      (∀ x : V → ZMod 2, ∀ v : V,
        c v * x v + d v * ∑ w : V, adjZ2 G v w * x w =
          ∑ w : V, adjZ2 G₂ v w * (a w * x w + b w * ∑ z : V, adjZ2 G w z * x z)) →
      let a' : V → ZMod 2 := fun v ↦ if G.Adj u v then a v + b v else a v
      let b' : V → ZMod 2 := fun v ↦ if v = u then a u + b u else b v
      let c' : V → ZMod 2 := fun v ↦ if G.Adj u v then c v + d v else c v
      let d' : V → ZMod 2 := fun v ↦ if v = u then c u + d u else d v
      (∀ v, a' v * d' v + b' v * c' v = 1) ∧
      (∀ x' : V → ZMod 2,
        (∀ v, a' v * x' v + b' v * ∑ w : V, adjZ2 (localComp G u) v w * x' w = 0) → x' = 0) ∧
      (∀ x' : V → ZMod 2, ∀ v : V,
        c' v * x' v + d' v * ∑ w : V, adjZ2 (localComp G u) v w * x' w =
          ∑ w : V, adjZ2 G₂ v w *
            (a' w * x' w + b' w * ∑ z : V, adjZ2 (localComp G u) w z * x' z)) := by
    intro G _ u _ a b c d hdet_g hinj_g hrel_g
    dsimp only
    have h2 : ∀ t : ZMod 2, t + t = 0 := by decide
    have hlink : ∀ x' : V → ZMod 2,
        let x : V → ZMod 2 := fun v ↦ x' v + if v = u then ∑ w : V, adjZ2 G u w * x' w else 0
        (∀ v, (if G.Adj u v then a v + b v else a v) * x' v +
            (if v = u then a u + b u else b v) * ∑ w : V, adjZ2 (localComp G u) v w * x' w =
            a v * x v + b v * ∑ w : V, adjZ2 G v w * x w) ∧
        (∀ v, (if G.Adj u v then c v + d v else c v) * x' v +
            (if v = u then c u + d u else d v) * ∑ w : V, adjZ2 (localComp G u) v w * x' w =
            c v * x v + d v * ∑ w : V, adjZ2 G v w * x w) := by
      intro x'
      set s := ∑ w : V, adjZ2 G u w * x' w
      set x : V → ZMod 2 := fun v ↦ x' v + if v = u then s else 0
      have hAx : ∀ v : V,
          (∑ w : V, adjZ2 G v w * x w) =
            (∑ w : V, adjZ2 G v w * x' w) + adjZ2 G v u * s := by
        intro v
        simp only [x, mul_add, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single u]
        · simp
        · intro w _ hw; simp [hw]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hAlc : ∀ v : V,
          (∑ w : V, adjZ2 (localComp G u) v w * x' w) =
            (∑ w : V, adjZ2 G v w * x' w) + adjZ2 G u v * (s + x' v) := by
        intro v
        have hterm : ∀ w : V, adjZ2 (localComp G u) v w * x' w =
            adjZ2 G v w * x' w + adjZ2 G u v * (adjZ2 G u w * x' w) +
              if w = v then adjZ2 G u v * x' v else 0 := by
          intro w
          simp only [adjZ2, localComp_adj]
          by_cases hwv : w = v
          · subst hwv
            by_cases h1 : G.Adj u w <;> simp [h1, h2]
          · by_cases h1 : G.Adj v w <;> by_cases h2' : G.Adj u v <;>
              by_cases h3 : G.Adj u w <;>
              simp [hwv, Ne.symm hwv, h1, h2', h3, h2]
        simp_rw [hterm, Finset.sum_add_distrib]
        have h1 : (∑ w : V, adjZ2 G u v * (adjZ2 G u w * x' w)) = adjZ2 G u v * s := by
          rw [← Finset.mul_sum]
        have h2' : (∑ w : V, if w = v then adjZ2 G u v * x' v else 0) = adjZ2 G u v * x' v := by
          rw [Finset.sum_eq_single v]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [h1, h2']; ring
      have hcomm_adj : ∀ v, adjZ2 G v u = adjZ2 G u v := fun v ↦ by
        simp [adjZ2, G.adj_comm v u]
      have hpair : ∀ (p q : V → ZMod 2) (v : V),
          (if G.Adj u v then p v + q v else p v) * x' v +
            (if v = u then p u + q u else q v) * ∑ w : V, adjZ2 (localComp G u) v w * x' w =
          p v * x v + q v * ∑ w : V, adjZ2 G v w * x w := by
        intro p q v
        rw [hAlc v, hAx v, hcomm_adj v]
        by_cases hvu : v = u
        · subst hvu
          have h0 : adjZ2 G v v = 0 := by simp [adjZ2]
          have hs_eq : (∑ w : V, adjZ2 G v w * x' w) = s := rfl
          simp only [G.loopless.irrefl, ↓reduceIte, h0, zero_mul, add_zero, x, hs_eq]
          ring
        · by_cases hadj : G.Adj u v
          · have h1 : adjZ2 G u v = 1 := by simp [adjZ2, hadj]
            simp only [hadj, hvu, ↓reduceIte, h1, one_mul, x, add_zero]
            have hq2 : q v * x' v + q v * x' v = 0 := h2 _
            calc (p v + q v) * x' v + q v * ((∑ w, adjZ2 G v w * x' w) + (s + x' v))
                = p v * x' v + q v * ((∑ w, adjZ2 G v w * x' w) + s) +
                    (q v * x' v + q v * x' v) := by ring
              _ = p v * x' v + q v * ((∑ w, adjZ2 G v w * x' w) + s) := by rw [hq2, add_zero]
          · have h0 : adjZ2 G u v = 0 := by simp [adjZ2, hadj]
            simp [hadj, hvu, h0, x]
      exact ⟨hpair a b, hpair c d⟩
    refine ⟨?_, ?_, ?_⟩
    · intro v
      by_cases hvu : v = u
      · subst hvu
        simp only [G.loopless.irrefl, ↓reduceIte]
        calc a v * (c v + d v) + (a v + b v) * c v
            = (a v * c v + a v * c v) + (a v * d v + b v * c v) := by ring
          _ = 1 := by rw [h2, zero_add, hdet_g v]
      · by_cases hadj : G.Adj u v
        · simp only [hadj, hvu, ↓reduceIte]
          calc (a v + b v) * d v + b v * (c v + d v)
              = (b v * d v + b v * d v) + (a v * d v + b v * c v) := by ring
            _ = 1 := by rw [h2, zero_add, hdet_g v]
        · simp [hadj, hvu, hdet_g v]
    · intro x' hx'
      set s := ∑ w : V, adjZ2 G u w * x' w
      set x : V → ZMod 2 := fun v ↦ x' v + if v = u then s else 0
      have hx0 : x = 0 := hinj_g x fun v ↦ by rw [← (hlink x').1 v]; exact hx' v
      have hnotu : ∀ w, w ≠ u → x' w = 0 := fun w hw ↦ by
        have h := congrFun hx0 w; simpa [x, hw] using h
      have hs0 : s = 0 := by
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        by_cases hw : w = u
        · subst hw; simp [adjZ2]
        · simp [hnotu w hw]
      ext v
      have h := congrFun hx0 v
      simpa [x, hs0] using h
    · intro x' v
      rw [(hlink x').2 v]
      simp_rw [(hlink x').1]
      exact hrel_g (fun w ↦ x' w + if w = u then ∑ z : V, adjZ2 G u z * x' z else 0) v
  intro k
  induction k with
  | zero =>
    intro G₁ _ a b c d hk hdet hinj hrel
    have hb0 : ∀ v, b v = 0 := fun v ↦ by
      by_contra hne
      have hb1 : b v = 1 := (zmod2_cases (b v)).resolve_left hne
      have hpos : 0 < (Finset.univ.filter fun w ↦ b w = 1).card :=
        Finset.card_pos.mpr ⟨v, by simp [hb1]⟩
      omega
    have had1 : ∀ v, a v = 1 ∧ d v = 1 := fun v ↦ by
      have h := hdet v; rw [hb0 v, zero_mul, add_zero] at h
      rcases zmod2_cases (a v) with h1 | h1 <;> rcases zmod2_cases (d v) with h2 | h2 <;>
        simp [h1, h2] at h ⊢
    have hG_eq : G₁ = G₂ := by
      ext u v
      by_cases huv : u = v
      · subst huv; simp
      · have h := hrel (Pi.single v 1) u
        have hsum1 : (∑ w : V, adjZ2 G₁ u w * (Pi.single v (1 : ZMod 2) : V → ZMod 2) w) =
            adjZ2 G₁ u v := by
          rw [Finset.sum_eq_single v]
          · simp
          · intro w _ hw; simp [Pi.single_eq_of_ne hw]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hsum2 : (∑ w : V, adjZ2 G₂ u w * (a w * (Pi.single v (1 : ZMod 2) : V → ZMod 2) w +
            b w * ∑ z : V, adjZ2 G₁ w z * (Pi.single v (1 : ZMod 2) : V → ZMod 2) z)) =
            adjZ2 G₂ u v := by
          rw [Finset.sum_eq_single v]
          · simp [hb0, (had1 v).1]
          · intro w _ hw; simp [hb0, Pi.single_eq_of_ne hw]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hsum1, hsum2, Pi.single_eq_of_ne huv, mul_zero, zero_add, (had1 u).2, one_mul] at h
        simp only [adjZ2] at h
        by_cases h1 : G₁.Adj u v <;> by_cases h2 : G₂.Adj u v <;> simp [h1, h2] at h ⊢
    rw [hG_eq]; exact LCRelated.refl _
  | succ k ih =>
    intro G₁ _ a b c d hk hdet hinj hrel
    by_cases hemp : (Finset.univ.filter fun v ↦ b v = 1) = ∅
    · exact ih G₁ a b c d (by rw [hemp, Finset.card_empty]; exact Nat.zero_le k) hdet hinj hrel
    · by_cases hcase1 : ∃ u : V, a u = 1 ∧ b u = 1
      · obtain ⟨u, hau, hbu⟩ := hcase1
        obtain ⟨hdet', hinj', hrel'⟩ := hstep_lc G₁ u a b c d hdet hinj hrel
        let b' : V → ZMod 2 := fun v ↦ if v = u then a u + b u else b v
        have hb'_card : (Finset.univ.filter fun v ↦ b' v = 1).card <
            (Finset.univ.filter fun v ↦ b v = 1).card := by
          refine Finset.card_lt_card ?_
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun v hv ↦ ?_, fun heq ↦ ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, b'] at hv ⊢
            by_cases hvu : v = u
            · subst hvu; simp [hau, hbu, zmod2_add_self] at hv
            · simpa [hvu] using hv
          · have hu_in : u ∈ Finset.univ.filter fun v ↦ b v = 1 := by simp [hbu]
            rw [← heq] at hu_in
            simp [b', hau, hbu, zmod2_add_self] at hu_in
        exact (LCRelated.localComp G₁ u).trans
          (ih (localComp G₁ u) _ b' _ _ (Nat.le_of_lt_succ (lt_of_lt_of_le hb'_card hk))
            hdet' hinj' hrel')
      · push Not at hcase1
        have ha0 : ∀ u, b u = 1 → a u = 0 := fun u hu ↦
          (zmod2_cases (a u)).resolve_right fun ha1 ↦ hcase1 u ha1 hu
        obtain ⟨w₀, hw₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have hbw₀ : b w₀ = 1 := (Finset.mem_filter.mp hw₀).2
        have hex_edge : ∃ u v : V, b u = 1 ∧ b v = 1 ∧ G₁.Adj u v := by
          by_contra hno
          push Not at hno
          have hzero : (Pi.single w₀ (1 : ZMod 2) : V → ZMod 2) = 0 := by
            refine hinj (Pi.single w₀ 1) fun v ↦ ?_
            have hsum : (∑ w : V, adjZ2 G₁ v w * (Pi.single w₀ (1 : ZMod 2) : V → ZMod 2) w) =
                adjZ2 G₁ v w₀ := by
              rw [Finset.sum_eq_single w₀]
              · simp
              · intro w _ hw; simp [Pi.single_eq_of_ne hw]
              · intro h; exact (h (Finset.mem_univ _)).elim
            rw [hsum]
            by_cases hbv : b v = 1
            · rw [ha0 v hbv, zero_mul, zero_add]
              have hna : ¬ G₁.Adj v w₀ := hno v w₀ hbv hbw₀
              simp [adjZ2, hna]
            · have hbv0 : b v = 0 := (zmod2_cases (b v)).resolve_right hbv
              have hne : v ≠ w₀ := fun h ↦ hbv (h ▸ hbw₀)
              simp [hbv0, Pi.single_eq_of_ne hne]
          have h10 := congrFun hzero w₀
          simp at h10
        obtain ⟨u, v, hbu, hbv, huv⟩ := hex_edge
        obtain ⟨hdet₁, hinj₁, hrel₁⟩ := hstep_lc G₁ u a b c d hdet hinj hrel
        let a₁ : V → ZMod 2 := fun w ↦ if G₁.Adj u w then a w + b w else a w
        let b₁ : V → ZMod 2 := fun w ↦ if w = u then a u + b u else b w
        let c₁ : V → ZMod 2 := fun w ↦ if G₁.Adj u w then c w + d w else c w
        let d₁ : V → ZMod 2 := fun w ↦ if w = u then c u + d u else d w
        have hb₁_eq : b₁ = b := funext fun w ↦ by
          by_cases hwu : w = u
          · subst hwu; simp [b₁, ha0 w hbu, hbu]
          · simp [b₁, hwu]
        have ha₁v : a₁ v = 1 := by simp [a₁, huv, ha0 v hbv, hbv]
        have hb₁v : b₁ v = 1 := by rw [hb₁_eq]; exact hbv
        obtain ⟨hdet₂, hinj₂, hrel₂⟩ :=
          hstep_lc (localComp G₁ u) v a₁ b₁ c₁ d₁ hdet₁ hinj₁ hrel₁
        let b₂ : V → ZMod 2 := fun w ↦ if w = v then a₁ v + b₁ v else b₁ w
        have hb₂_card : (Finset.univ.filter fun w ↦ b₂ w = 1).card <
            (Finset.univ.filter fun w ↦ b w = 1).card := by
          rw [← hb₁_eq]
          refine Finset.card_lt_card ?_
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun w hw ↦ ?_, fun heq ↦ ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, b₂] at hw ⊢
            by_cases hwv : w = v
            · subst hwv; simp [ha₁v, hb₁v, zmod2_add_self] at hw
            · simpa [hwv] using hw
          · have hv_in : v ∈ Finset.univ.filter fun w ↦ b₁ w = 1 := by simp [hb₁v]
            rw [← heq] at hv_in
            simp [b₂, ha₁v, hb₁v, zmod2_add_self] at hv_in
        exact ((LCRelated.localComp G₁ u).trans (LCRelated.localComp _ v)).trans
          (ih (localComp (localComp G₁ u) v) _ b₂ _ _
            (Nat.le_of_lt_succ (lt_of_lt_of_le hb₂_card hk)) hdet₂ hinj₂ hrel₂)

/-- **Van den Nest–Dehaene–De Moor (2004) Theorem 2 (`van2004graphical`)**:
two graph states are LC-equivalent if and only if their graphs are LC-related. -/
theorem lcEquiv_graphState_iff_lcRelated (G₁ G₂ : SimpleGraph V) :
    LCEquiv (graphState G₁) (graphState G₂) ↔ LCRelated G₁ G₂ := by
  classical
  constructor
  · intro hlc
    rw [lcEquiv_iff] at hlc
    obtain ⟨θ, U, hU, hU_eq⟩ := hlc
    obtain ⟨a, b, c, d, φ, hdet, hmat, hsymp, _⟩ := exists_pauliOp_conj_of_localClifford U hU
    have hstab_G₂ : ∀ P : PauliOp V, P.toLin (graphState G₂) = graphState G₂ →
        P.symplecticVec ∈ (graphStabilizerCode G₂).symplecticSubspace := by
      intro P hP
      have hcomm : ∀ u : V, Commute P (graphStabilizerGen G₂ u) := by
        intro u
        have h1 : (P * graphStabilizerGen G₂ u).toLin (graphState G₂) = graphState G₂ := by
          rw [PauliOp.toLin_mul, LinearMap.comp_apply, graphStabilizerGen_toLin_graphState, hP]
        have h2 : (graphStabilizerGen G₂ u * P).toLin (graphState G₂) = graphState G₂ := by
          rw [PauliOp.toLin_mul, LinearMap.comp_apply, hP, graphStabilizerGen_toLin_graphState]
        by_contra hnc
        rw [PauliOp.commute_iff_symplecticInner_eq_zero] at hnc
        have hinner1 : PauliOp.symplecticInner P.symplecticVec
            (graphStabilizerGen G₂ u).symplecticVec = 1 :=
          (zmod2_cases _).resolve_left hnc
        have hanti : P * graphStabilizerGen G₂ u =
            PauliOp.negOne * (graphStabilizerGen G₂ u * P) := by
          ext
          · simp only [PauliOp.phase_mul, PauliOp.phase_negOne, PauliOp.xVec_mul,
              PauliOp.zVec_negOne, Pi.zero_apply, zero_mul, Finset.sum_const_zero, ZMod.val_zero]
            have hsum_eq : (∑ q : V, P.zVec q * (graphStabilizerGen G₂ u).xVec q) +
                (∑ q : V, (graphStabilizerGen G₂ u).zVec q * P.xVec q) = 1 := by
              rw [← Finset.sum_add_distrib]
              simpa [PauliOp.symplecticInner_def, PauliOp.symplecticVec_apply, add_comm, mul_comm]
                using hinner1
            rcases zmod2_cases (∑ q : V, P.zVec q * (graphStabilizerGen G₂ u).xVec q) with
                hA | hA <;>
              rcases zmod2_cases (∑ q : V, (graphStabilizerGen G₂ u).zVec q * P.xVec q) with
                hB | hB
            · rw [hA, hB, add_zero] at hsum_eq
              exact ((by decide : (0 : ZMod 2) ≠ 1) hsum_eq).elim
            · rw [hA, hB, ZMod.val_zero, val_one_zmod2]
              have h4 : (4 : ZMod 4) = 0 := rfl
              calc P.phase + (graphStabilizerGen G₂ u).phase + 2 * (0 : ℕ)
                  = P.phase + (graphStabilizerGen G₂ u).phase + 4 := by
                    simp only [Nat.cast_zero, mul_zero, add_zero, h4]
                _ = 2 + ((graphStabilizerGen G₂ u).phase + P.phase + 2 * (1 : ℕ)) +
                      2 * (0 : ℕ) := by
                    push_cast; ring
            · rw [hA, hB, ZMod.val_zero, val_one_zmod2]; push_cast; ring
            · rw [hA, hB, zmod2_add_self] at hsum_eq
              exact ((by decide : (0 : ZMod 2) ≠ 1) hsum_eq).elim
          · simp [PauliOp.xVec_mul, add_comm]
          · simp [PauliOp.zVec_mul, add_comm]
        have hneg_eq : graphState G₂ = -(graphState G₂) := by
          have := congrArg (fun Q : PauliOp V ↦ Q.toLin (graphState G₂)) hanti
          rw [h1, PauliOp.toLin_mul, LinearMap.comp_apply, h2] at this
          have hneg_lin : (PauliOp.negOne (ι := V)).toLin (graphState G₂) = -(graphState G₂) := by
            ext x
            rw [PauliOp.toLin_def, PiLp.neg_apply]
            change ((PauliOp.negOne (ι := V)).toMatrix *ᵥ (graphState G₂).ofLp) x =
              -((graphState G₂).ofLp x)
            rw [PauliOp.toMatrix_negOne, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply]
          rwa [hneg_lin] at this
        have hzero : graphState G₂ = 0 := by
          have h2eq : (2 : ℂ) • graphState G₂ = 0 := by
            ext x
            have hx := congrFun (congrArg WithLp.ofLp hneg_eq) x
            simp only [PiLp.neg_apply] at hx
            simp only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
            linear_combination hx
          exact (smul_eq_zero.mp h2eq).resolve_left (by norm_num)
        have hn := graphState_norm G₂
        rw [hzero, norm_zero] at hn; norm_num at hn
      have hcent : P ∈ (graphStabilizerCode G₂).centralizer := by
        rw [StabilizerCode.mem_centralizer_iff_symplecticInner]
        intro v hv
        obtain ⟨Q, hQ, rfl⟩ := StabilizerCode.mem_symplecticSubspace_iff.mp hv
        rw [PauliOp.symplecticInner_comm, ← PauliOp.commute_iff_symplecticInner_eq_zero]
        rw [graphStabilizerCode_stabilizer_eq] at hQ
        refine Subgroup.closure_induction (p := fun Q _ ↦ Commute P Q) ?_ (Commute.one_right P)
          (fun _ _ _ _ h1 h2 ↦ h1.mul_right h2) (fun Q hQm h1 ↦ by
            have hQm' : Q ∈ (graphStabilizerCode G₂).stabilizer := by
              rwa [graphStabilizerCode_stabilizer_eq]
            rwa [StabilizerCode.inv_eq_self (C := graphStabilizerCode G₂) hQm']) hQ
        rintro _ ⟨u, rfl⟩; exact hcomm u
      by_contra hnot
      have hlog : (graphStabilizerCode G₂).IsNontrivialLogical P :=
        (StabilizerCode.isNontrivialLogical_def _ _).mpr ⟨hcent, hnot⟩
      have hpos : 0 < (graphStabilizerCode G₂).numLogicalQubits :=
        (StabilizerCode.exists_isNontrivialLogical_iff _).mp ⟨P, hlog⟩
      rw [numLogicalQubits_graphStabilizerCode G₂] at hpos
      omega
    have hsymp_G₂ : ∀ v ∈ (graphStabilizerCode G₂).symplecticSubspace,
        ∀ q : V, (v q).2 = ∑ w : V, adjZ2 G₂ q w * (v w).1 := by
      intro v hv
      obtain ⟨Q, hQ, rfl⟩ := StabilizerCode.mem_symplecticSubspace_iff.mp hv
      rw [graphStabilizerCode_stabilizer_eq] at hQ
      refine Subgroup.closure_induction (p := fun Q _ ↦ ∀ q : V,
          (Q.symplecticVec q).2 = ∑ w : V, adjZ2 G₂ q w * (Q.symplecticVec w).1) ?_ ?_ ?_ ?_ hQ
      · rintro _ ⟨u, rfl⟩ q
        simp only [PauliOp.symplecticVec_apply, graphStabilizerGen_xVec, graphStabilizerGen_zVec]
        rw [Finset.sum_eq_single u]
        · simp [adjZ2, G₂.adj_comm q u]
        · intro w _ hw; simp [Pi.single_eq_of_ne hw]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro q; simp
      · intro P Q _ _ hP hQ q
        simp only [PauliOp.symplecticVec_mul, Pi.add_apply, Prod.snd_add, Prod.fst_add, mul_add,
          Finset.sum_add_distrib, hP q, hQ q]
      · intro Q _ hQ q; simpa [PauliOp.symplecticVec_inv] using hQ q
    have hφ_stab : ∀ P ∈ (graphStabilizerCode G₁).stabilizer,
        (φ P).toLin (graphState G₂) = graphState G₂ := by
      intro P hP
      have hP_G₁ : P.toLin (graphState G₁) = graphState G₁ :=
        (StabilizerCode.mem_codeSubspace_iff.mp (graphState_mem_codeSubspace G₁)) P hP
      have hact := pauliOp_toLin_tensorLin_eq_of_conj U P (φ P) (hmat P) (graphState G₁)
      rw [← hU_eq, map_smul, hact, hP_G₁]
    have hex_Px : ∀ x : V → ZMod 2, ∃ P ∈ (graphStabilizerCode G₁).stabilizer,
        P.xVec = x ∧ P.zVec = fun v ↦ ∑ w : V, adjZ2 G₁ v w * x w := by
      intro x
      have hv_mem : (fun q ↦ (x q, ∑ w : V, adjZ2 G₁ q w * x w)) ∈
          (graphStabilizerCode G₁).symplecticSubspace := by
        have hlin : (fun q ↦ (x q, ∑ w : V, adjZ2 G₁ q w * x w)) =
            ∑ w : V, x w • (graphStabilizerGen G₁ w).symplecticVec := by
          ext q
          · simp only [Finset.sum_apply, Prod.fst_sum, Pi.smul_apply, Prod.smul_fst, smul_eq_mul,
              PauliOp.symplecticVec_apply, graphStabilizerGen_xVec]
            rw [Finset.sum_eq_single q]
            · simp
            · intro w _ hw; simp [Pi.single_eq_of_ne (Ne.symm hw)]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · simp only [Finset.sum_apply, Prod.snd_sum, Pi.smul_apply, Prod.smul_snd, smul_eq_mul,
              PauliOp.symplecticVec_apply, graphStabilizerGen_zVec]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            simp only [adjZ2, G₁.adj_comm q w]
            by_cases h : G₁.Adj w q <;> simp [h]
        rw [hlin]
        refine Submodule.sum_mem _ fun w _ ↦ Submodule.smul_mem _ _ ?_
        refine StabilizerCode.mem_symplecticSubspace_iff.mpr
          ⟨graphStabilizerGen G₁ w, ?_, rfl⟩
        rw [graphStabilizerCode_stabilizer_eq]
        exact Subgroup.subset_closure ⟨w, rfl⟩
      obtain ⟨P, hP, hPeq⟩ := StabilizerCode.mem_symplecticSubspace_iff.mp hv_mem
      refine ⟨P, hP, funext fun q ↦ ?_, funext fun q ↦ ?_⟩
      · simpa [PauliOp.symplecticVec_apply] using congrArg Prod.fst (congrFun hPeq q)
      · simpa [PauliOp.symplecticVec_apply] using congrArg Prod.snd (congrFun hPeq q)
    refine lcRelated_of_symplectic_relation a b c d hdet ?_ ?_
    · intro x hx
      obtain ⟨P, hP, hPx, hPz⟩ := hex_Px x
      have hφP_mem := hstab_G₂ (φ P) (hφ_stab P hP)
      have hφx0 : (φ P).xVec = 0 := funext fun v ↦ by
        rw [(hsymp P v).1, hPx, hPz]; exact hx v
      have hφz0 : (φ P).zVec = 0 := funext fun v ↦ by
        have h := hsymp_G₂ (φ P).symplecticVec hφP_mem v
        simpa [PauliOp.symplecticVec_apply, hφx0] using h
      ext v
      have h1 : a v * x v + b v * (∑ w, adjZ2 G₁ v w * x w) = 0 := hx v
      have h2 : c v * x v + d v * (∑ w, adjZ2 G₁ v w * x w) = 0 := by
        have hv := congrFun hφz0 v
        rwa [(hsymp P v).2, hPx, hPz] at hv
      have hcomb : (a v * d v + b v * c v) * x v =
          d v * (a v * x v + b v * ∑ w, adjZ2 G₁ v w * x w) +
          b v * (c v * x v + d v * ∑ w, adjZ2 G₁ v w * x w) := by
        have h2z : ∀ t : ZMod 2, t + t = 0 := by decide
        calc (a v * d v + b v * c v) * x v
            = (a v * d v + b v * c v) * x v +
                (d v * b v * ∑ w, adjZ2 G₁ v w * x w + d v * b v * ∑ w, adjZ2 G₁ v w * x w) := by
              rw [h2z, add_zero]
          _ = _ := by ring
      rw [hdet v, one_mul, h1, h2, mul_zero, mul_zero, add_zero] at hcomb
      exact hcomb
    · intro x v
      obtain ⟨P, hP, hPx, hPz⟩ := hex_Px x
      have hφP_mem := hstab_G₂ (φ P) (hφ_stab P hP)
      have h := hsymp_G₂ (φ P).symplecticVec hφP_mem v
      simp only [PauliOp.symplecticVec_apply] at h
      rw [(hsymp P v).2, hPx, hPz] at h
      rw [h]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [(hsymp P w).1, hPx, hPz]
  · exact lcEquiv_of_lcRelated

end Papers.arxiv_2603_25219

end
