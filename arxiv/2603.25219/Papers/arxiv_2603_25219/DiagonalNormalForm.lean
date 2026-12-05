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

public import Papers.arxiv_2603_25219.CliffordEquiv

import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Diagonal-Equivalence Graph-State Normal Form

This module proves the computational-basis support characterization of stabilizer states, the
existence of an information set for any binary linear subspace, and the graph-state normal form
for diagonally equivalent stabilizer states (`diagonal_equiv_to_graphState_xRot_zRot`): if two
stabilizer states `ψ₁, ψ₂` satisfy
$$e^{i\varphi} \bigotimes_{v \in V} Z(\theta_v) |\psi_1\rangle = |\psi_2\rangle,$$
then there exist graph states `graphState G₁', graphState G₂'` LC-equivalent to `ψ₁, ψ₂`, an
independent set `S` common to both `G₁'` and `G₂'` with identical edges incident to `S`, and
angles `α, β` such that
$$\Big(\bigotimes_{u \in S} X(\alpha_u) \bigotimes_{v \notin S} Z(\beta_v)\Big) |G_1'\rangle
  = |G_2'\rangle.$$
-/

public section

noncomputable section

open Complex Matrix Finset
open InformationTheory.Coding
open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2603_25219

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma val_one_zmod2 : (1 : ZMod 2).val = 1 := by decide

/-- The computational-basis support of a pure stabilizer state containing `0` equals the
`X`-projection of its symplectic subspace. -/
theorem support_eq_xRange_of_stabilizerState (C : StabilizerCode V)
    (hmax : C.numLogicalQubits = 0) {ψ : QubitHilbert V}
    (hψ : ψ ∈ C.codeSubspace) (hψ0 : ψ.ofLp 0 ≠ 0) (x : V → ZMod 2) :
    ψ.ofLp x ≠ 0 ↔ ∃ P ∈ C.stabilizer, P.xVec = x := by
  classical
  let πX : C.symplecticSubspace →ₗ[ZMod 2] (V → ZMod 2) :=
    { toFun := fun v q ↦ (v.1 q).1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hrev : ∀ P ∈ C.stabilizer, ψ.ofLp P.xVec ≠ 0 := fun P hP ↦ by
    have hfix := congrFun (congrArg WithLp.ofLp
      ((StabilizerCode.mem_codeSubspace_iff.mp hψ) P hP)) P.xVec
    rw [PauliOp.toLin_def] at hfix
    change (P.toMatrix *ᵥ ψ.ofLp) P.xVec = ψ.ofLp P.xVec at hfix
    simp only [Matrix.mulVec, dotProduct, PauliOp.toMatrix_apply] at hfix
    rw [Finset.sum_eq_single (0 : V → ZMod 2)] at hfix
    · simp only [zero_add, ↓reduceIte, Pi.zero_apply, mul_zero, ZMod.val_zero, pow_zero,
        Finset.prod_const_one, mul_one] at hfix
      intro h0; rw [h0] at hfix
      have hI_ne : (Complex.I : ℂ) ^ P.phase.val ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
      exact mul_ne_zero hI_ne hψ0 hfix
    · intro v _ hv
      have hne : P.xVec ≠ v + P.xVec := fun h ↦ hv (by simpa using h.symm)
      rw [ite_eq_right hne, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  constructor
  · intro hψx
    let Z₀ : Submodule (ZMod 2) (V → ZMod 2) :=
      { carrier := {z | (fun q ↦ ((0 : ZMod 2), z q)) ∈ C.symplecticSubspace}
        add_mem' := fun {z₁ z₂} h₁ h₂ ↦ by
          change (fun q ↦ ((0 : ZMod 2), (z₁ + z₂) q)) ∈ C.symplecticSubspace
          have heq : (fun q ↦ ((0 : ZMod 2), (z₁ + z₂) q)) =
              (fun q ↦ ((0 : ZMod 2), z₁ q)) + (fun q ↦ ((0 : ZMod 2), z₂ q)) :=
            funext fun q ↦ by simp
          rw [heq]
          exact C.symplecticSubspace.add_mem h₁ h₂
        zero_mem' := by convert C.symplecticSubspace.zero_mem using 1
        smul_mem' := fun c {z} hz ↦ by
          change (fun q ↦ ((0 : ZMod 2), (c • z) q)) ∈ C.symplecticSubspace
          have heq : (fun q ↦ ((0 : ZMod 2), (c • z) q)) =
              c • (fun q ↦ ((0 : ZMod 2), z q)) :=
            funext fun q ↦ by simp
          rw [heq]
          exact C.symplecticSubspace.smul_mem c hz }
    have hx_orth : ∀ z ∈ Z₀, ∑ q : V, z q * x q = 0 := by
      intro z hz
      obtain ⟨P, hP, hPeq⟩ := StabilizerCode.mem_symplecticSubspace_iff.mp hz
      have hPx : P.xVec = 0 := funext fun q ↦ by
        simpa [PauliOp.symplecticVec_apply] using congrArg Prod.fst (congrFun hPeq q)
      have hPz : P.zVec = z := funext fun q ↦ by
        simpa [PauliOp.symplecticVec_apply] using congrArg Prod.snd (congrFun hPeq q)
      have hdiag : ∀ y : V → ZMod 2,
          (Complex.I ^ P.phase.val * ∏ q : V, (-1 : ℂ) ^ (z q * y q).val) * ψ.ofLp y =
            ψ.ofLp y := fun y ↦ by
        have hfix := congrFun (congrArg WithLp.ofLp
          ((StabilizerCode.mem_codeSubspace_iff.mp hψ) P hP)) y
        rw [PauliOp.toLin_def] at hfix
        change (P.toMatrix *ᵥ ψ.ofLp) y = ψ.ofLp y at hfix
        simp only [Matrix.mulVec, dotProduct, PauliOp.toMatrix_apply, hPx, hPz, add_zero] at hfix
        rw [Finset.sum_eq_single y] at hfix
        · simpa using hfix
        · intro v _ hv; rw [ite_eq_right hv.symm, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hI1 : Complex.I ^ P.phase.val = 1 := by
        have h0 := hdiag 0
        simp only [Pi.zero_apply, mul_zero, ZMod.val_zero, pow_zero, Finset.prod_const_one,
          mul_one] at h0
        exact mul_right_cancel₀ hψ0 (by simpa using h0)
      have hx1 : (∏ q : V, (-1 : ℂ) ^ (z q * x q).val) = 1 := by
        have hx := hdiag x
        rw [hI1, one_mul] at hx
        exact mul_right_cancel₀ hψx (by simpa using hx)
      rw [Finset.prod_pow_eq_pow_sum] at hx1
      have hev : Even (∑ q : V, (z q * x q).val) := by
        by_contra hno
        have hodd : Odd (∑ q : V, (z q * x q).val) := Nat.not_even_iff_odd.mp hno
        rw [hodd.neg_one_pow] at hx1; norm_num at hx1
      obtain ⟨k, hk⟩ := hev
      have hcast : ((∑ q : V, (z q * x q).val : ℕ) : ZMod 2) = ∑ q : V, z q * x q := by
        simp [Nat.cast_sum]
      rw [← hcast, hk]; push_cast; exact (by decide : ∀ t : ZMod 2, t + t = 0) _
    let Z₀_perp : Submodule (ZMod 2) (V → ZMod 2) :=
      { carrier := {y | ∀ z ∈ Z₀, ∑ q : V, z q * y q = 0}
        add_mem' := fun {y₁ y₂} h₁ h₂ z hz ↦ by
          simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib, h₁ z hz, h₂ z hz, add_zero]
        zero_mem' := fun _ _ ↦ by simp
        smul_mem' := fun c {y} hy z hz ↦ by
          simp only [Pi.smul_apply, smul_eq_mul]
          have : (∑ q : V, z q * (c * y q)) = c * ∑ q : V, z q * y q := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ by ring
          rw [this, hy z hz, mul_zero] }
    have hle : LinearMap.range πX ≤ Z₀_perp := by
      rintro y ⟨v, rfl⟩ z hz
      have hiso := C.symplecticSubspace_le_orthogonal v.2 _ hz
      rw [PauliOp.symplecticBilin_apply, PauliOp.symplecticInner_def] at hiso
      simpa [πX, mul_comm] using hiso
    have hfin_ker : Module.finrank (ZMod 2) (LinearMap.ker πX) = Module.finrank (ZMod 2) Z₀ := by
      let e : LinearMap.ker πX ≃ₗ[ZMod 2] Z₀ :=
        { toFun := fun v ↦ ⟨fun q ↦ (v.1.1 q).2, by
            change (fun q ↦ ((0 : ZMod 2), (v.1.1 q).2)) ∈ C.symplecticSubspace
            have heq : (fun q ↦ ((0 : ZMod 2), (v.1.1 q).2)) = v.1.1 :=
              funext fun q ↦ Prod.ext (congrFun v.2 q).symm rfl
            rw [heq]; exact v.1.2⟩
          invFun := fun z ↦ ⟨⟨fun q ↦ (0, z.1 q), z.2⟩, rfl⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          left_inv := fun v ↦ by
            apply Subtype.ext; apply Subtype.ext; ext q
            · exact (congrFun v.2 q).symm
            · rfl
          right_inv := fun _ ↦ rfl }
      exact LinearEquiv.finrank_eq e
    let ev : (V → ZMod 2) →ₗ[ZMod 2] (Z₀ →ₗ[ZMod 2] ZMod 2) :=
      { toFun := fun y ↦
          { toFun := fun z ↦ ∑ q : V, z.1 q * y q
            map_add' := fun z₁ z₂ ↦ by
              simp_rw [Submodule.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
            map_smul' := fun c z ↦ by
              simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
                ← Finset.mul_sum] }
        map_add' := fun y₁ y₂ ↦ by
          ext z
          change (∑ q : V, z.1 q * (y₁ q + y₂ q)) = (∑ q : V, z.1 q * y₁ q) + ∑ q : V, z.1 q * y₂ q
          simp_rw [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c y ↦ by
          ext z
          change (∑ q : V, z.1 q * (c * y q)) = c * ∑ q : V, z.1 q * y q
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ by ring }
    have hker_ev : LinearMap.ker ev = Z₀_perp := by
      ext y
      simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, ev, LinearMap.coe_mk,
        AddHom.coe_mk, Subtype.forall]
      rfl
    have hfin_perp : Module.finrank (ZMod 2) Z₀_perp + Module.finrank (ZMod 2) Z₀ ≤
        Fintype.card V := by
      have hrn := LinearMap.finrank_range_add_finrank_ker ev
      rw [hker_ev, Module.finrank_pi] at hrn
      have hsurj : Function.Surjective ev := by
        intro f
        obtain ⟨Z₀', hcompl⟩ := Submodule.exists_isCompl Z₀
        let g : (V → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
          f.comp (Submodule.projectionOnto Z₀ Z₀' hcompl)
        have hg : g.comp Z₀.subtype = f := by
          ext ⟨z, hz⟩
          change f (Submodule.projectionOnto Z₀ Z₀' hcompl z) = f ⟨z, hz⟩
          rw [Submodule.projectionOnto_apply_left hcompl ⟨z, hz⟩]
        refine ⟨fun q ↦ g (Pi.single q 1), ?_⟩
        ext ⟨z, hz⟩
        have hz_eq : z = ∑ q : V, z q • Pi.single q (1 : ZMod 2) := by
          ext p
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          rw [Finset.sum_eq_single p]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hgz : g z = f ⟨z, hz⟩ := by
          have := LinearMap.congr_fun hg ⟨z, hz⟩
          simpa using this
        rw [← hgz]
        conv_rhs => rw [hz_eq, map_sum]
        simp [ev, map_smul, smul_eq_mul]
      have hrg : Module.finrank (ZMod 2) (LinearMap.range ev) = Module.finrank (ZMod 2) Z₀ := by
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq]
      omega
    have hfin_symp : Module.finrank (ZMod 2) C.symplecticSubspace = Fintype.card V := by
      have hle' := C.finrank_symplecticSubspace_le_card
      rw [StabilizerCode.numLogicalQubits_def] at hmax; omega
    have hrn_pi := LinearMap.finrank_range_add_finrank_ker πX
    rw [hfin_symp, hfin_ker] at hrn_pi
    have heq_sub : LinearMap.range πX = Z₀_perp :=
      Submodule.eq_of_le_of_finrank_le hle (by omega)
    have hx_in : x ∈ LinearMap.range πX := by rw [heq_sub]; exact hx_orth
    obtain ⟨v, hv⟩ := hx_in
    obtain ⟨P, hP, hPeq⟩ := StabilizerCode.mem_symplecticSubspace_iff.mp v.2
    refine ⟨P, hP, funext fun q ↦ ?_⟩
    have h1 := congrArg Prod.fst (congrFun hPeq q)
    have h2 := congrFun hv q
    simpa [PauliOp.symplecticVec_apply, πX] using h1.trans h2
  · rintro ⟨P, hP, rfl⟩
    exact hrev P hP

omit [Fintype V] [DecidableEq V] in
/-- Every subspace `W ≤ (V → ZMod 2)` admits an information set `T : Finset V`, i.e., a coordinate
subset on which restriction `W → (T → ZMod 2)` is bijective. -/
theorem exists_informationSet [Finite V] (W : Submodule (ZMod 2) (V → ZMod 2)) :
    ∃ T : Finset V, Function.Bijective (fun w : W ↦ (fun t : ↥T ↦ w.1 t.1)) := by
  classical
  let := Fintype.ofFinite V
  let valid : Finset (Finset V) :=
    Finset.univ.filter fun T ↦ Function.Surjective (fun w : W ↦ (fun t : ↥T ↦ w.1 t.1))
  have hne : valid.Nonempty := by
    refine ⟨∅, ?_⟩
    simp only [valid, Finset.mem_filter, Finset.mem_univ, true_and]
    intro g; exact ⟨0, funext fun t ↦ (Finset.notMem_empty t.1 t.2).elim⟩
  obtain ⟨T, hT_mem, hT_max⟩ := valid.exists_max_image Finset.card hne
  have hT_surj : Function.Surjective (fun w : W ↦ (fun t : ↥T ↦ w.1 t.1)) :=
    (Finset.mem_filter.mp hT_mem).2
  refine ⟨T, ?_, hT_surj⟩
  intro w₁ w₂ h12
  apply Subtype.ext
  by_contra hne'
  have hex : ∃ v₀ : V, (w₁.1 - w₂.1) v₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne' (sub_eq_zero.mp (funext hall))
  obtain ⟨v₀, hv₀⟩ := hex
  have hv₀_val : (w₁.1 - w₂.1) v₀ = 1 := (zmod2_cases _).resolve_left hv₀
  have hv₀_notT : v₀ ∉ T := fun hv₀T ↦ by
    have h0 := congrFun h12 ⟨v₀, hv₀T⟩
    exact hv₀ (sub_eq_zero.mpr h0)
  have hins : insert v₀ T ∈ valid := by
    simp only [valid, Finset.mem_filter, Finset.mem_univ, true_and]
    intro g
    obtain ⟨u, hu⟩ := hT_surj fun t : ↥T ↦ g ⟨t.1, Finset.mem_insert_of_mem t.2⟩
    let c : ZMod 2 := g ⟨v₀, Finset.mem_insert_self v₀ T⟩ - u.1 v₀
    refine ⟨u + c • (w₁ - w₂), funext fun ⟨v, hv⟩ ↦ ?_⟩
    rcases Finset.mem_insert.mp hv with rfl | hvT
    · simp [c, hv₀_val]
    · have h0 : (w₁.1 - w₂.1) v = 0 := sub_eq_zero.mpr (congrFun h12 ⟨v, hvT⟩)
      have huv : u.1 v = g ⟨v, hv⟩ := congrFun hu ⟨v, hvT⟩
      simp [h0, huv]
  have hle := hT_max (insert v₀ T) hins
  rw [Finset.card_insert_of_notMem hv₀_notT] at hle
  omega

/-- Given a maximal stabilizer state `ψ` with `ψ.ofLp 0 ≠ 0` and an information set `T` of its
computational-basis support `W`, applying `hadamard` on `S = Tᶜ` followed by diagonal Cliffords
`zRot (k_v * π/2)` on `v ∈ T` produces a graph state `graphState G` whose graph `G` has `S`
independent and whose `S`–`T` biadjacency depends only on `(W, T)`. -/
private lemma stabilizerState_to_graphState_with_fixed_biadj
    (C : StabilizerCode V) (hmax : C.numLogicalQubits = 0) {ψ : QubitHilbert V}
    (hψ_norm : ‖ψ‖ = 1) (hψ : ψ ∈ C.codeSubspace) (hψ0 : ψ.ofLp 0 ≠ 0)
    (W : Submodule (ZMod 2) (V → ZMod 2))
    (hW : ∀ x, x ∈ W ↔ ∃ P ∈ C.stabilizer, P.xVec = x)
    (T : Finset V) (hT : Function.Bijective (fun w : W ↦ (fun t : ↥T ↦ w.1 t.1))) :
    ∃ (G : SimpleGraph V) (k : V → ℤ) (φ : ℝ),
      G.IsIndepSet ((Tᶜ : Finset V) : Set V) ∧
      (∀ u ∈ Tᶜ, ∀ t : ↥T, G.Adj u t.1 ↔ ((Equiv.ofBijective _ hT).symm (Pi.single t 1)).1 u = 1) ∧
      Complex.exp (Complex.I * φ) •
        tensorLin (fun v ↦ if v ∈ Tᶜ then hadamard else zRot ((k v : ℝ) * (Real.pi / 2))) ψ =
        graphState G := by
  classical
  set S : Finset V := Tᶜ
  let eT : W ≃ (↥T → ZMod 2) := Equiv.ofBijective _ hT
  let A : ↥T → V → ZMod 2 := fun t u ↦ (eT.symm (Pi.single t 1)).1 u
  have hA_T : ∀ t t' : ↥T, A t t'.1 = if t' = t then 1 else 0 := fun t t' ↦ by
    have h := congrFun (eT.apply_symm_apply (Pi.single t (1 : ZMod 2))) t'
    change A t t'.1 = (Pi.single t (1 : ZMod 2) : ↥T → ZMod 2) t' at h
    rwa [Pi.single_apply] at h
  let HS : V → Matrix.unitaryGroup (ZMod 2) ℂ := fun v ↦ if v ∈ S then hadamard else 1
  have hHS : ∀ v, HS v ∈ clifford1 := fun v ↦ by
    by_cases hv : v ∈ S <;> simp [HS, hv, hadamard_mem_clifford1, clifford1.one_mem]
  let C' := conjStabilizerCode HS hHS C
  have hmax' : C'.numLogicalQubits = 0 := by rw [numLogicalQubits_conjStabilizerCode, hmax]
  have hswapS : ∀ (P : PauliOp V) (q : V),
      (localCliffordConj HS hHS P).xVec q = (if q ∈ S then P.zVec q else P.xVec q) ∧
      (localCliffordConj HS hHS P).zVec q = (if q ∈ S then P.xVec q else P.zVec q) := fun P q ↦ by
    have h := localCliffordConj_hadamardOnSet_symplecticVec S P q
    constructor
    · have h1 := congrArg Prod.fst h
      by_cases hq : q ∈ S <;> simpa [HS, hq, PauliOp.symplecticVec_apply] using h1
    · have h2 := congrArg Prod.snd h
      by_cases hq : q ∈ S <;> simpa [HS, hq, PauliOp.symplecticVec_apply] using h2
  have hker' : ∀ P' ∈ C'.stabilizer, P'.xVec = 0 → P' = 1 := by
    intro P' hP' hx0
    rw [mem_conjStabilizerCode_stabilizer_iff] at hP'
    obtain ⟨P, hP, rfl⟩ := hP'
    have hPx_W : P.xVec ∈ W := (hW P.xVec).mpr ⟨P, hP, rfl⟩
    have hPx_T : ∀ t : ↥T, P.xVec t.1 = 0 := fun t ↦ by
      have htS : t.1 ∉ S := by simp [S, t.2]
      have h1 := (hswapS P t.1).1
      rw [congrFun hx0 t.1, ite_eq_right htS] at h1
      exact h1.symm
    have hPx0 : P.xVec = 0 := congrArg Subtype.val (hT.1 (funext hPx_T) : (⟨P.xVec, hPx_W⟩ : W) = 0)
    have hPz_S : ∀ u ∈ S, P.zVec u = 0 := fun u hu ↦ by
      have h1 := (hswapS P u).1
      rw [congrFun hx0 u, ite_eq_left hu] at h1
      exact h1.symm
    have hPz_T : ∀ t : ↥T, P.zVec t.1 = 0 := fun t ↦ by
      obtain ⟨Qt, hQt, hQtx⟩ := (hW (eT.symm (Pi.single t 1)).1).mp (eT.symm (Pi.single t 1)).2
      have hcomm := C.comm_stabilizer hP hQt
      rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def] at hcomm
      have hsum : (∑ q : V, ((P.symplecticVec q).1 * (Qt.symplecticVec q).2 +
          (P.symplecticVec q).2 * (Qt.symplecticVec q).1)) = P.zVec t.1 := by
        rw [Finset.sum_eq_single t.1]
        · have ht1 : Qt.xVec t.1 = 1 := by rw [hQtx]; simpa [A] using hA_T t t
          simp [PauliOp.symplecticVec_apply, hPx0, ht1]
        · intro q _ hqt
          by_cases hqS : q ∈ S
          · simp [PauliOp.symplecticVec_apply, hPx0, hPz_S q hqS]
          · have hqT : q ∈ T := by simpa [S] using hqS
            have hq0 : Qt.xVec q = 0 := by
              rw [hQtx]
              have hne : (⟨q, hqT⟩ : ↥T) ≠ t := fun h ↦ hqt (congrArg Subtype.val h)
              simpa [A, hne] using hA_T t ⟨q, hqT⟩
            simp [PauliOp.symplecticVec_apply, hPx0, hq0]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rwa [hsum] at hcomm
    have hPz0 : P.zVec = 0 := funext fun q ↦ by
      by_cases hqS : q ∈ S
      · exact hPz_S q hqS
      · exact hPz_T ⟨q, by simpa [S] using hqS⟩
    have hPsymp0 : P.symplecticVec = 0 := funext fun q ↦ by
      simp [PauliOp.symplecticVec_apply, hPx0, hPz0]
    rw [StabilizerCode.eq_one_of_symplecticVec_eq_zero hP hPsymp0, map_one]
  -- Apply `stabilizerState_to_graphState_of_ker_piX_eq_bot` to `C'` and `tensorLin HS ψ`!
  have hψ1_norm : ‖tensorLin HS ψ‖ = 1 := by rw [norm_tensorLin, hψ_norm]
  have hψ1_mem : tensorLin HS ψ ∈ C'.codeSubspace :=
    (tensorLin_mem_conjStabilizerCode_iff HS hHS C ψ).mpr hψ
  obtain ⟨G, k, φ, hG_adj, hk_zero, hφ⟩ :=
    stabilizerState_to_graphState_of_ker_piX_eq_bot C' hmax' hψ1_norm hψ1_mem hker'
  -- Every `P' ∈ C'.stabilizer` with `P'.xVec = Pi.single u 1` (`u ∈ S`) comes from a pure-`Z`
  -- stabilizer `Q ∈ C.stabilizer` with `Q.xVec = 0`, `Q.zVec|_S = e_u`, `Q.zVec t = A t u`.
  have hS_gen : ∀ u ∈ S, ∀ P' ∈ C'.stabilizer, P'.xVec = Pi.single u 1 →
      (∀ w ∈ S, P'.zVec w = 0) ∧ (∀ t : ↥T, P'.zVec t.1 = A t u) ∧ P'.phase = 0 := by
    intro u hu P' hP' hP'x
    rw [mem_conjStabilizerCode_stabilizer_iff] at hP'
    obtain ⟨Q, hQ, rfl⟩ := hP'
    have hQx_W : Q.xVec ∈ W := (hW Q.xVec).mpr ⟨Q, hQ, rfl⟩
    have hQx_T : ∀ t : ↥T, Q.xVec t.1 = 0 := fun t ↦ by
      have htS : t.1 ∉ S := by simp [S, t.2]
      have hne : t.1 ≠ u := fun h ↦ htS (h ▸ hu)
      have h1 := (hswapS Q t.1).1
      rw [congrFun hP'x t.1, Pi.single_eq_of_ne hne, ite_eq_right htS] at h1
      exact h1.symm
    have hQx0 : Q.xVec = 0 := congrArg Subtype.val (hT.1 (funext hQx_T) : (⟨Q.xVec, hQx_W⟩ : W) = 0)
    have hQz_S : ∀ w ∈ S, Q.zVec w = if w = u then 1 else 0 := fun w hw ↦ by
      have h1 := (hswapS Q w).1
      rw [congrFun hP'x w, Pi.single_apply, ite_eq_left hw] at h1
      exact h1.symm
    have hz_S : ∀ w ∈ S, (localCliffordConj HS hHS Q).zVec w = 0 := fun w hw ↦ by
      rw [(hswapS Q w).2, ite_eq_left hw, hQx0, Pi.zero_apply]
    have hz_T : ∀ t : ↥T, (localCliffordConj HS hHS Q).zVec t.1 = A t u := fun t ↦ by
      have htS : t.1 ∉ S := by simp [S, t.2]
      rw [(hswapS Q t.1).2, ite_eq_right htS]
      obtain ⟨Qt, hQt, hQtx⟩ := (hW (eT.symm (Pi.single t 1)).1).mp (eT.symm (Pi.single t 1)).2
      have hcomm := C.comm_stabilizer hQ hQt
      rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def] at hcomm
      have hne_tu : t.1 ≠ u := fun h ↦ htS (h ▸ hu)
      have hsum : (∑ q : V, ((Q.symplecticVec q).1 * (Qt.symplecticVec q).2 +
          (Q.symplecticVec q).2 * (Qt.symplecticVec q).1)) = Q.zVec t.1 + A t u := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t.1)]
        have hterm_t : (Q.symplecticVec t.1).1 * (Qt.symplecticVec t.1).2 +
            (Q.symplecticVec t.1).2 * (Qt.symplecticVec t.1).1 = Q.zVec t.1 := by
          have ht1 : Qt.xVec t.1 = 1 := by rw [hQtx]; simpa [A] using hA_T t t
          simp [PauliOp.symplecticVec_apply, hQx0, ht1]
        rw [hterm_t]; congr 1
        rw [Finset.sum_eq_single u]
        · simp [PauliOp.symplecticVec_apply, hQx0, hQz_S u hu, hQtx, A]
        · intro q hq hqu
          have hqt : q ≠ t.1 := (Finset.mem_erase.mp hq).1
          by_cases hqS : q ∈ S
          · simp [PauliOp.symplecticVec_apply, hQx0, hQz_S q hqS, hqu]
          · have hqT : q ∈ T := by simpa [S] using hqS
            have hq0 : Qt.xVec q = 0 := by
              rw [hQtx]
              have hne : (⟨q, hqT⟩ : ↥T) ≠ t := fun h ↦ hqt (congrArg Subtype.val h)
              simpa [A, hne] using hA_T t ⟨q, hqT⟩
            simp [PauliOp.symplecticVec_apply, hQx0, hq0]
        · intro h; exact (h (Finset.mem_erase.mpr ⟨hne_tu.symm, Finset.mem_univ _⟩)).elim
      rw [hsum] at hcomm
      exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ hcomm
    have hQph0 : Q.phase = 0 := by
      have hfix := congrFun (congrArg WithLp.ofLp
        ((StabilizerCode.mem_codeSubspace_iff.mp hψ) Q hQ)) 0
      rw [PauliOp.toLin_def] at hfix
      change (Q.toMatrix *ᵥ ψ.ofLp) 0 = ψ.ofLp 0 at hfix
      simp only [Matrix.mulVec, dotProduct, PauliOp.toMatrix_apply, hQx0, add_zero] at hfix
      rw [Finset.sum_eq_single (0 : V → ZMod 2)] at hfix
      · simp only [↓reduceIte, Pi.zero_apply, mul_zero, ZMod.val_zero, pow_zero,
          Finset.prod_const_one, mul_one] at hfix
        have hI1 : Complex.I ^ Q.phase.val = 1 := mul_right_cancel₀ hψ0 (by simpa using hfix)
        have hp : Q.phase = 0 ∨ Q.phase = 1 ∨ Q.phase = 2 ∨ Q.phase = 3 := by
          generalize Q.phase = p; revert p; decide
        rcases hp with h | h | h | h
        · exact h
        · rw [h, show (1 : ZMod 4).val = 1 by decide, pow_one] at hI1
          have := congrArg Complex.im hI1; norm_num at this
        · rw [h, show (2 : ZMod 4).val = 2 by decide, Complex.I_sq] at hI1; norm_num at hI1
        · rw [h, show (3 : ZMod 4).val = 3 by decide] at hI1
          have h3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
          rw [h3] at hI1; have := congrArg Complex.im hI1; norm_num at this
      · intro v _ hv; rw [ite_eq_right hv.symm, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hP'ph0 : (localCliffordConj HS hHS Q).phase = 0 := by
      let P' := localCliffordConj HS hHS Q
      have hP'_eq_loc : P'.toMatrix = tensorMatrix (fun q ↦ pauli1 (P'.xVec q) (P'.zVec q)) := by
        rw [← localCliffordConj_toMatrix HS hHS Q, pauliOp_toMatrix_eq_tensorMatrix Q, hQph0, hQx0]
        simp only [Pi.zero_apply, zero_mul, ZMod.val_zero, Nat.cast_zero, Finset.sum_const_zero,
          sub_zero, pow_zero, one_smul]
        rw [tensorMatrix_conjTranspose, tensorMatrix_mul, tensorMatrix_mul]
        congr 1; funext q
        rw [(hswapS Q q).1, (hswapS Q q).2]
        by_cases hqS : q ∈ S
        · simp only [HS, hqS, ↓reduceIte, hQx0, Pi.zero_apply]
          rcases zmod2_cases (Q.zVec q) with h0 | h1
          · rw [h0]; simp
          · rw [h1, hadamard_conj_pauli1.2]
        · simp [HS, hqS, hQx0]
      have hP'_sum0 : ∑ q : V, (((P'.xVec q * P'.zVec q).val : ZMod 4)) = 0 := by
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        by_cases hqu : q = u
        · subst hqu; simp [P', hz_S q hu]
        · have hxq : P'.xVec q = 0 := by rw [congrFun hP'x q, Pi.single_eq_of_ne hqu]
          simp [hxq]
      have hI_eq : Complex.I ^ P'.phase.val = 1 := by
        have h1 := pauliOp_toMatrix_eq_tensorMatrix P'
        rw [hP'_sum0, sub_zero, hP'_eq_loc] at h1
        have hent := congrFun (congrFun h1 P'.xVec) 0
        rw [Matrix.smul_apply, smul_eq_mul] at hent
        have hne0 : tensorMatrix (fun q ↦ pauli1 (P'.xVec q) (P'.zVec q)) P'.xVec 0 ≠ 0 := by
          rw [tensorMatrix_apply]
          refine Finset.prod_ne_zero_iff.mpr fun q _ ↦ ?_
          rw [pauli1_apply, Pi.zero_apply, zero_add, ite_eq_left rfl]
          simp [pow_ne_zero _ Complex.I_ne_zero]
        exact mul_right_cancel₀ hne0 (by simpa using hent.symm)
      have hp : P'.phase = 0 ∨ P'.phase = 1 ∨ P'.phase = 2 ∨ P'.phase = 3 := by
        generalize P'.phase = p; revert p; decide
      rcases hp with h | h | h | h
      · exact h
      · rw [h, show (1 : ZMod 4).val = 1 by decide, pow_one] at hI_eq
        have := congrArg Complex.im hI_eq; norm_num at this
      · rw [h, show (2 : ZMod 4).val = 2 by decide, Complex.I_sq] at hI_eq; norm_num at hI_eq
      · rw [h, show (3 : ZMod 4).val = 3 by decide] at hI_eq
        have h3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
        rw [h3] at hI_eq; have := congrArg Complex.im hI_eq; norm_num at this
    exact ⟨hz_S, hz_T, hP'ph0⟩
  have hk_S : ∀ u ∈ S, k u = 0 := fun u hu ↦
    hk_zero u fun P' hP' hP'x ↦
      ⟨(hS_gen u hu P' hP' hP'x).1 u hu, (hS_gen u hu P' hP' hP'x).2.2⟩
  have hex_P' : ∀ u : V, ∃ P' ∈ C'.stabilizer, P'.xVec = Pi.single u 1 := by
    intro u
    let πX' : C'.symplecticSubspace →ₗ[ZMod 2] (V → ZMod 2) :=
      { toFun := fun v q ↦ (v.1 q).1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hinj' : Function.Injective πX' := by
      intro x y hxy; apply Subtype.ext
      obtain ⟨P, hP, hPeq⟩ := StabilizerCode.mem_symplecticSubspace_iff.mp
        (C'.symplecticSubspace.sub_mem x.2 y.2)
      have hx0 : P.xVec = 0 := funext fun q ↦ by
        have h1 : P.xVec q = (x.1 q).1 - (y.1 q).1 := by
          simpa [PauliOp.symplecticVec_apply] using congrArg Prod.fst (congrFun hPeq q)
        have hq : (x.1 q).1 = (y.1 q).1 := congrFun hxy q
        rw [h1, hq, sub_self]; rfl
      rw [hker' P hP hx0, PauliOp.symplecticVec_one] at hPeq
      exact sub_eq_zero.mp hPeq.symm
    have hdim' : Module.finrank (ZMod 2) C'.symplecticSubspace =
        Module.finrank (ZMod 2) (V → ZMod 2) := by
      have hle := C'.finrank_symplecticSubspace_le_card
      rw [StabilizerCode.numLogicalQubits_def] at hmax'
      rw [Module.finrank_pi]; omega
    have hsurj' := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim').mp hinj'
    obtain ⟨v, hv⟩ := hsurj' (Pi.single u 1)
    obtain ⟨P', hP', hP'eq⟩ := StabilizerCode.mem_symplecticSubspace_iff.mp v.2
    refine ⟨P', hP', funext fun q ↦ ?_⟩
    have h1 := congrArg Prod.fst (congrFun hP'eq q)
    have h2 := congrFun hv q
    simpa [PauliOp.symplecticVec_apply, πX'] using h1.trans h2
  refine ⟨G, k, φ, ?_, ?_, ?_⟩
  · intro u hu w hw _ hadj
    obtain ⟨_, hall⟩ := (hG_adj u w).mp hadj
    obtain ⟨P', hP', hP'x⟩ := hex_P' u
    have h1 := hall P' hP' hP'x
    have h0 := (hS_gen u hu P' hP' hP'x).1 w hw
    exact (by decide : (0 : ZMod 2) ≠ 1) (h0.symm.trans h1)
  · intro u hu t
    rw [hG_adj u t.1]
    have hne : u ≠ t.1 := fun h ↦ (by simp [S, t.2] : t.1 ∉ S) (h ▸ hu)
    constructor
    · rintro ⟨_, hall⟩
      obtain ⟨P', hP', hP'x⟩ := hex_P' u
      have h1 := hall P' hP' hP'x
      have hA := (hS_gen u hu P' hP' hP'x).2.1 t
      change A t u = 1
      rwa [← hA]
    · intro hAt
      refine ⟨hne, fun P' hP' hP'x ↦ ?_⟩
      rw [(hS_gen u hu P' hP' hP'x).2.1 t]
      exact hAt
  · have hprod_eq : (fun v ↦ if v ∈ S then hadamard else zRot ((k v : ℝ) * (Real.pi / 2))) =
        fun v ↦ zRot ((k v : ℝ) * (Real.pi / 2)) * HS v := funext fun v ↦ by
      by_cases hv : v ∈ S
      · simp [hv, HS, hk_S v hv]
      · simp [hv, HS]
    rw [hprod_eq]
    have hcomp := LinearMap.congr_fun
      (tensorLin_comp (fun v ↦ zRot ((k v : ℝ) * (Real.pi / 2))) HS) ψ
    rw [LinearMap.comp_apply] at hcomp
    rwa [hcomp] at hφ

/-- **Graph-state normal form for diagonally equivalent stabilizer states**:
if two pure stabilizer states `ψ₁, ψ₂` satisfy
`Complex.exp (Complex.I * φ) • tensorLin (fun v ↦ zRot (θ v)) ψ₁ = ψ₂`,
then there exist graph states `graphState G₁'`, `graphState G₂'` LC-equivalent to `ψ₁`, `ψ₂`
respectively, an independent set `S : Finset V` common to both `G₁'` and `G₂'` with identical
edges incident to `S`, and angles `α, β : V → ℝ` such that
`tensorLin (fun v ↦ if v ∈ S then xRot (α v) else zRot (β v)) (graphState G₁') = graphState G₂'`. -/
theorem diagonal_equiv_to_graphState_xRot_zRot {ψ₁ ψ₂ : QubitHilbert V}
    (hψ₁ : IsStabilizerState ψ₁) (hψ₂ : IsStabilizerState ψ₂)
    (φ : ℝ) (θ : V → ℝ)
    (hdiag : Complex.exp (Complex.I * φ) • tensorLin (fun v ↦ zRot (θ v)) ψ₁ = ψ₂) :
    ∃ (G₁' G₂' : SimpleGraph V) (S : Finset V) (α β : V → ℝ),
      LCEquiv ψ₁ (graphState G₁') ∧
      LCEquiv ψ₂ (graphState G₂') ∧
      G₁'.IsIndepSet (S : Set V) ∧
      G₂'.IsIndepSet (S : Set V) ∧
      (∀ u ∈ S, ∀ v : V, G₁'.Adj u v ↔ G₂'.Adj u v) ∧
      tensorLin (fun v ↦ if v ∈ S then xRot (α v) else zRot (β v)) (graphState G₁') =
        graphState G₂' := by
  classical
  have hnorm₁ : ‖ψ₁‖ = 1 := ((isStabilizerState_iff _).mp hψ₁).1
  have hex₀ : ∃ x₀ : V → ZMod 2, ψ₁.ofLp x₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : ψ₁ = 0 := by ext x; exact hall x
    rw [h0, norm_zero] at hnorm₁; norm_num at hnorm₁
  obtain ⟨x₀, hx₀⟩ := hex₀
  let Xshift : V → Matrix.unitaryGroup (ZMod 2) ℂ :=
    fun v ↦ if x₀ v = 1 then xRot Real.pi else 1
  have hXshift : ∀ v, Xshift v ∈ clifford1 := fun v ↦ by
    by_cases hv : x₀ v = 1 <;> simp [Xshift, hv, xRot_pi_mem_clifford1, clifford1.one_mem]
  let ψ₁' := tensorLin Xshift ψ₁
  let ψ₂' := tensorLin Xshift ψ₂
  have hlc₁ : LCEquiv ψ₁ ψ₁' := (lcEquiv_iff _ _).mpr ⟨0, Xshift, hXshift, by simp [ψ₁']⟩
  have hlc₂ : LCEquiv ψ₂ ψ₂' := (lcEquiv_iff _ _).mpr ⟨0, Xshift, hXshift, by simp [ψ₂']⟩
  have hst₁' : IsStabilizerState ψ₁' := isStabilizerState_of_lcEquiv hψ₁ hlc₁
  have hst₂' : IsStabilizerState ψ₂' := isStabilizerState_of_lcEquiv hψ₂ hlc₂
  have hX_Z : ∀ t : ℝ, xRot Real.pi * zRot t = phaseGate t * (zRot (-t) * xRot Real.pi) := by
    intro t
    apply Subtype.ext
    ext i j
    simp only [Submonoid.coe_mul, coe_phaseGate, coe_zRot, xRot_pi_eq_pauli1, Matrix.mul_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, zRotMat_apply, pauli1_apply]
    have hsum : ∀ f : ZMod 2 → ℂ, ∑ x : ZMod 2, f x = f 0 + f 1 := fun f ↦ by
      have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    rw [hsum, hsum]
    simp only [hsum]
    rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl <;>
      simp [val_one_zmod2, (by decide : (1 : ZMod 2) + 1 = 0),
        (by decide : (1 : ZMod 2) ≠ 0), ← Complex.exp_add]
  let θ' : V → ℝ := fun v ↦ if x₀ v = 1 then -θ v else θ v
  let φ' : ℝ := φ + ∑ v : V, if x₀ v = 1 then θ v else 0
  have hdiag' : Complex.exp (Complex.I * φ') • tensorLin (fun v ↦ zRot (θ' v)) ψ₁' = ψ₂' := by
    have hU_vec : ∀ (U : V → Matrix.unitaryGroup (ZMod 2) ℂ) (v : QubitHilbert V),
        (tensorLin U v).ofLp =
          (tensorMatrix fun q ↦ (U q : Matrix (ZMod 2) (ZMod 2) ℂ)) *ᵥ v.ofLp := fun U v ↦
      funext fun y ↦ by
        rw [tensorLin_ofLp]
        change (∑ x, (∏ q, (U q : Matrix (ZMod 2) (ZMod 2) ℂ) (y q) (x q)) * v.ofLp x) =
          ∑ x, tensorMatrix (fun q ↦ (U q : Matrix (ZMod 2) (ZMod 2) ℂ)) y x * v.ofLp x
        exact Finset.sum_congr rfl fun x _ ↦ by rw [tensorMatrix_apply]
    have hmat_eq :
        tensorMatrix (fun v ↦ ((Xshift v * zRot (θ v) : Matrix.unitaryGroup (ZMod 2) ℂ) :
          Matrix (ZMod 2) (ZMod 2) ℂ)) =
        Complex.exp (Complex.I * ∑ v : V, if x₀ v = 1 then θ v else 0) •
          tensorMatrix (fun v ↦ ((zRot (θ' v) * Xshift v : Matrix.unitaryGroup (ZMod 2) ℂ) :
            Matrix (ZMod 2) (ZMod 2) ℂ)) := by
      have hfac : ∀ v : V,
          ((Xshift v * zRot (θ v) : Matrix.unitaryGroup (ZMod 2) ℂ) :
            Matrix (ZMod 2) (ZMod 2) ℂ) =
          Complex.exp (Complex.I * if x₀ v = 1 then θ v else 0) •
            ((zRot (θ' v) * Xshift v : Matrix.unitaryGroup (ZMod 2) ℂ) :
              Matrix (ZMod 2) (ZMod 2) ℂ) := fun v ↦ by
        by_cases hv : x₀ v = 1
        · simp only [Xshift, θ', hv, ↓reduceIte, hX_Z, Submonoid.coe_mul, coe_phaseGate,
            Matrix.smul_mul, Matrix.one_mul]
        · simp [Xshift, θ', hv]
      rw [show (fun v ↦ ((Xshift v * zRot (θ v) : Matrix.unitaryGroup (ZMod 2) ℂ) :
          Matrix (ZMod 2) (ZMod 2) ℂ)) = _ from funext hfac, tensorMatrix_smul_fun]
      congr 1
      rw [← Complex.exp_sum, ← Finset.mul_sum]; push_cast; rfl
    have h1 : tensorLin (fun v ↦ Xshift v * zRot (θ v)) ψ₁ =
        Complex.exp (Complex.I * ∑ v : V, if x₀ v = 1 then θ v else 0) •
          tensorLin (fun v ↦ zRot (θ' v)) ψ₁' := by
      have hcomp := LinearMap.congr_fun (tensorLin_comp (fun v ↦ zRot (θ' v)) Xshift) ψ₁
      rw [LinearMap.comp_apply] at hcomp
      change _ = _ • tensorLin (fun v ↦ zRot (θ' v)) (tensorLin Xshift ψ₁)
      rw [hcomp]
      ext y
      have hL := congrFun (hU_vec (fun v ↦ Xshift v * zRot (θ v)) ψ₁) y
      have hR := congrFun (hU_vec (fun v ↦ zRot (θ' v) * Xshift v) ψ₁) y
      rw [PiLp.smul_apply, smul_eq_mul, hL, hR, hmat_eq, Matrix.smul_mulVec, Pi.smul_apply,
        smul_eq_mul]
    have h2 : tensorLin Xshift ψ₂ = Complex.exp (Complex.I * φ) •
        tensorLin (fun v ↦ Xshift v * zRot (θ v)) ψ₁ := by
      rw [← hdiag, map_smul]
      congr 1
      have hcomp := LinearMap.congr_fun (tensorLin_comp Xshift (fun v ↦ zRot (θ v))) ψ₁
      simpa using hcomp
    rw [show ψ₂' = tensorLin Xshift ψ₂ from rfl, h2, h1, smul_smul, ← Complex.exp_add]
    congr 2; simp only [φ']; push_cast; ring
  have hψ₁'0 : ψ₁'.ofLp 0 ≠ 0 := by
    have hval : ψ₁'.ofLp 0 = ψ₁.ofLp x₀ := by
      rw [tensorLin_ofLp, Finset.sum_eq_single x₀]
      · simp only [Pi.zero_apply]
        have hprod1 : (∏ v : V, (Xshift v : Matrix (ZMod 2) (ZMod 2) ℂ) 0 (x₀ v)) = 1 :=
          Finset.prod_eq_one fun v _ ↦ by
            rcases zmod2_cases (x₀ v) with h0 | h1
            · simp [Xshift, h0]
            · simp [Xshift, h1, xRot_pi_eq_pauli1, pauli1_apply,
                (by decide : (1 : ZMod 2) + 1 = 0)]
        rw [hprod1, one_mul]
      · intro x _ hx
        simp only [Pi.zero_apply]
        have hex : ∃ v : V, x v ≠ x₀ v := by
          by_contra hall; push Not at hall; exact hx (funext hall)
        obtain ⟨v, hv⟩ := hex
        have h0 : (∏ w : V, (Xshift w : Matrix (ZMod 2) (ZMod 2) ℂ) 0 (x w)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ v) (by
            rcases zmod2_cases (x₀ v) with h0 | h1 <;> rcases zmod2_cases (x v) with h2 | h2
            · exact (hv (h2.trans h0.symm)).elim
            · simp [Xshift, h0, h2]
            · simp [Xshift, h1, h2, xRot_pi_eq_pauli1, pauli1_apply]
            · exact (hv (h2.trans h1.symm)).elim)
        rw [h0, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rwa [hval]
  have hψ₂'0 : ψ₂'.ofLp 0 ≠ 0 := by
    have h0 := congrFun (congrArg WithLp.ofLp hdiag') 0
    rw [PiLp.smul_apply, smul_eq_mul, tensorLin_zRot_ofLp] at h0
    simp only [Pi.zero_apply, ↓reduceIte, Finset.prod_const_one, one_mul] at h0
    rw [← h0]
    exact mul_ne_zero (Complex.exp_ne_zero _) hψ₁'0
  obtain ⟨hnorm₁', C₁, hmax₁, hmem₁⟩ := (isStabilizerState_iff _).mp hst₁'
  obtain ⟨hnorm₂', C₂, hmax₂, hmem₂⟩ := (isStabilizerState_iff _).mp hst₂'
  let W : Submodule (ZMod 2) (V → ZMod 2) :=
    LinearMap.range ({ toFun := fun v : C₁.symplecticSubspace ↦ fun q ↦ (v.1 q).1
                       map_add' := fun _ _ ↦ rfl
                       map_smul' := fun _ _ ↦ rfl } :
      C₁.symplecticSubspace →ₗ[ZMod 2] (V → ZMod 2))
  have hW₁ : ∀ x, x ∈ W ↔ ∃ P ∈ C₁.stabilizer, P.xVec = x := fun x ↦ by
    constructor
    · rintro ⟨⟨v, hv⟩, rfl⟩
      obtain ⟨P, hP, hPeq⟩ := StabilizerCode.mem_symplecticSubspace_iff.mp hv
      exact ⟨P, hP, funext fun q ↦ by
        simpa [PauliOp.symplecticVec_apply] using congrArg Prod.fst (congrFun hPeq q)⟩
    · rintro ⟨P, hP, rfl⟩
      exact ⟨⟨P.symplecticVec, StabilizerCode.mem_symplecticSubspace_iff.mpr ⟨P, hP, rfl⟩⟩,
        funext fun q ↦ by simp [PauliOp.symplecticVec_apply]⟩
  have hsupp_eq : ∀ x, ψ₁'.ofLp x ≠ 0 ↔ ψ₂'.ofLp x ≠ 0 := fun x ↦ by
    have hx := congrFun (congrArg WithLp.ofLp hdiag') x
    rw [PiLp.smul_apply, smul_eq_mul, tensorLin_zRot_ofLp] at hx
    rw [← hx]
    have hprod_ne : (∏ v : V, if x v = 0 then (1 : ℂ) else Complex.exp (Complex.I * θ' v)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun v _ ↦ by
        split_ifs
        · exact one_ne_zero
        · exact Complex.exp_ne_zero _
    have hc_ne : Complex.exp (Complex.I * φ') *
        (∏ v : V, if x v = 0 then (1 : ℂ) else Complex.exp (Complex.I * θ' v)) ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) hprod_ne
    rw [← mul_assoc]
    exact ⟨fun h ↦ mul_ne_zero hc_ne h, fun h h0 ↦ h (by rw [h0, mul_zero])⟩
  have hW₂ : ∀ x, x ∈ W ↔ ∃ P ∈ C₂.stabilizer, P.xVec = x := fun x ↦ by
    rw [hW₁ x, ← support_eq_xRange_of_stabilizerState C₁ hmax₁ hmem₁ hψ₁'0 x, hsupp_eq x,
      support_eq_xRange_of_stabilizerState C₂ hmax₂ hmem₂ hψ₂'0 x]
  obtain ⟨T, hT⟩ := exists_informationSet W
  obtain ⟨G₁', k₁, φ₁, hInd₁, hAdj₁, hEq₁⟩ :=
    stabilizerState_to_graphState_with_fixed_biadj C₁ hmax₁ hnorm₁' hmem₁ hψ₁'0 W hW₁ T hT
  obtain ⟨G₂', k₂, φ₂, hInd₂, hAdj₂, hEq₂⟩ :=
    stabilizerState_to_graphState_with_fixed_biadj C₂ hmax₂ hnorm₂' hmem₂ hψ₂'0 W hW₂ T hT
  set S : Finset V := Tᶜ
  let α : V → ℝ := fun v ↦ θ' v
  let β : V → ℝ := fun v ↦ θ' v + ((k₂ v - k₁ v : ℤ) : ℝ) * (Real.pi / 2)
  have hlc_G₁' : LCEquiv ψ₁ (graphState G₁') := by
    refine hlc₁.trans ((lcEquiv_iff _ _).mpr ⟨φ₁, fun v ↦ if v ∈ S then hadamard
      else zRot ((k₁ v : ℝ) * (Real.pi / 2)), fun v ↦ ?_, hEq₁⟩)
    by_cases hv : v ∈ S
    · simp [hv, hadamard_mem_clifford1]
    · simp [hv, zRot_int_mul_pi_div_two_mem_clifford1]
  have hlc_G₂' : LCEquiv ψ₂ (graphState G₂') := by
    refine hlc₂.trans ((lcEquiv_iff _ _).mpr ⟨φ₂, fun v ↦ if v ∈ S then hadamard
      else zRot ((k₂ v : ℝ) * (Real.pi / 2)), fun v ↦ ?_, hEq₂⟩)
    by_cases hv : v ∈ S
    · simp [hv, hadamard_mem_clifford1]
    · simp [hv, zRot_int_mul_pi_div_two_mem_clifford1]
  have hAdj_S : ∀ u ∈ S, ∀ v : V, G₁'.Adj u v ↔ G₂'.Adj u v := by
    intro u hu v
    by_cases hvS : v ∈ S
    · have h1 : ¬ G₁'.Adj u v := fun hadj ↦ hInd₁ hu hvS (G₁'.ne_of_adj hadj) hadj
      have h2 : ¬ G₂'.Adj u v := fun hadj ↦ hInd₂ hu hvS (G₂'.ne_of_adj hadj) hadj
      exact iff_of_false h1 h2
    · have hvT : v ∈ T := by simpa [S] using hvS
      rw [hAdj₁ u hu ⟨v, hvT⟩, hAdj₂ u hu ⟨v, hvT⟩]
  let L₁ : V → Matrix.unitaryGroup (ZMod 2) ℂ :=
    fun v ↦ if v ∈ S then hadamard else zRot ((k₁ v : ℝ) * (Real.pi / 2))
  let L₂ : V → Matrix.unitaryGroup (ZMod 2) ℂ :=
    fun v ↦ if v ∈ S then hadamard else zRot ((k₂ v : ℝ) * (Real.pi / 2))
  have hrel_phase :
      Complex.exp (Complex.I * (φ₂ + φ' - φ₁)) •
        tensorLin (fun v ↦ if v ∈ S then xRot (α v) else zRot (β v)) (graphState G₁') =
        graphState G₂' := by
    have hL_prod : (fun v ↦ if v ∈ S then xRot (α v) else zRot (β v)) =
        fun v ↦ L₂ v * (zRot (θ' v) * (L₁ v)⁻¹) := by
      funext v
      by_cases hv : v ∈ S
      · simp only [hv, ↓reduceIte, L₁, L₂, α]
        have hH_inv : hadamard⁻¹ = hadamard := inv_eq_of_mul_eq_one_right hadamard_mul_self
        rw [hH_inv, xRot_eq, mul_assoc]
      · simp only [hv, ↓reduceIte, L₁, L₂, β, zRot_inv, ← zRot_add]
        congr 1; push_cast; ring
    rw [hL_prod, ← hEq₁, map_smul, smul_smul, ← Complex.exp_add]
    change Complex.exp (Complex.I * (↑φ₂ + ↑φ' - ↑φ₁) + Complex.I * ↑φ₁) •
        tensorLin (fun v ↦ L₂ v * (zRot (θ' v) * (L₁ v)⁻¹)) (tensorLin L₁ ψ₁') = graphState G₂'
    have hcomp1 := LinearMap.congr_fun
      (tensorLin_comp (fun v ↦ L₂ v * (zRot (θ' v) * (L₁ v)⁻¹)) L₁) ψ₁'
    rw [LinearMap.comp_apply] at hcomp1
    rw [hcomp1]
    have hcancel : (fun v ↦ L₂ v * (zRot (θ' v) * (L₁ v)⁻¹) * L₁ v) =
        fun v ↦ L₂ v * zRot (θ' v) := funext fun v ↦ by
      rw [mul_assoc, mul_assoc, inv_mul_cancel, mul_one]
    rw [hcancel]
    have hcomp2 := LinearMap.congr_fun (tensorLin_comp L₂ (fun v ↦ zRot (θ' v))) ψ₁'
    rw [LinearMap.comp_apply] at hcomp2
    rw [← hcomp2]
    have h3 : Complex.exp (Complex.I * (↑φ₂ + ↑φ' - ↑φ₁) + Complex.I * ↑φ₁) •
        tensorLin L₂ (tensorLin (fun v ↦ zRot (θ' v)) ψ₁') =
        Complex.exp (Complex.I * φ₂) • tensorLin L₂ ψ₂' := by
      rw [← hdiag', map_smul, smul_smul, ← Complex.exp_add]
      congr 2; ring
    rw [h3, hEq₂]
  have hphase1 : Complex.exp (Complex.I * (↑φ₂ + ↑φ' - ↑φ₁)) = 1 := by
    have h0 := congrFun (congrArg WithLp.ofLp hrel_phase) 0
    rw [PiLp.smul_apply, smul_eq_mul, tensorLin_xRot_zRot_graphState G₁' S hInd₁,
      graphState_ofLp_eq_graphPhase, graphState_ofLp_eq_graphPhase, graphPhase_zero,
      graphPhase_zero, mul_one] at h0
    have hprodZ0 : (∏ v ∈ Sᶜ, if (0 : V → ZMod 2) v = 0 then (1 : ℂ) else
        Complex.exp (Complex.I * β v)) = 1 := by simp
    have hprodX0 : (∏ u ∈ S, if Odd (Sᶜ.filter fun v ↦ G₁'.Adj u v ∧ (0 : V → ZMod 2) v = 1).card
        then Complex.exp (Complex.I * α u) else 1) = 1 := by
      refine Finset.prod_eq_one fun u _ ↦ ?_
      have hemp : (Sᶜ.filter fun v ↦ G₁'.Adj u v ∧ (0 : V → ZMod 2) v = 1) = ∅ := by
        ext v; simp
      rw [hemp, Finset.card_empty, ite_eq_right (by decide : ¬ Odd (0 : ℕ))]
    rw [hprodZ0, hprodX0, mul_one, one_mul] at h0
    have hnorm_ne : ((Real.sqrt 2 : ℂ)⁻¹ ^ Fintype.card V) ≠ 0 :=
      pow_ne_zero _
        (inv_ne_zero (by exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)))
    exact mul_right_cancel₀ hnorm_ne (by simpa using h0)
  rw [hphase1, one_smul] at hrel_phase
  exact ⟨G₁', G₂', S, α, β, hlc_G₁', hlc_G₂', hInd₁, hInd₂, hAdj_S, hrel_phase⟩

end Papers.arxiv_2603_25219

end
