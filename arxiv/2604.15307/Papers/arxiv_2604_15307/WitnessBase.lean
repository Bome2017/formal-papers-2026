module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenta Kasai, "Heuristic Search for
   Minimum-Distance Upper-Bound Witnesses in Quantum APM-LDPC Codes", arXiv:2604.15307 (v1),
   https://arxiv.org/abs/2604.15307v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15307.FiberAndCRT
public import Papers.arxiv_2604_15307.GraphAndDecoder

/-!
# Algebraic Evaluation and Witness Verification Helpers for APM-LDPC Codes

Shared evaluation formulas, orthogonality criteria, affine-family constructors, Tanner `8`-cycle
connectivity lemmas, and modulo-`Q` quotient-check reductions supporting the Lemma 4.1
counterexample and Section 7 concrete witness verifications for Kenta Kasai, *Heuristic Search for
Minimum-Distance Upper-Bound Witnesses in Quantum APM-LDPC Codes* (`arXiv:2604.15307v1`).

## Main declarations

* Affine evaluation and block-matrix entry formulas:
  `evalAff`, `evalAffInv`, `affinePerm_eq_evalAff`, `affinePerm_inv_eq_evalAffInv`,
  `permMatrix_eq_ite`, `ite_one_zero_eq_one_iff`,
  `affineHX_apply`, `affineHZ_apply`, `affinePsi_apply`.
* Commutation-based CSS orthogonality:
  `affineAPMFamily_psi_eq_zero_of_comm`, `affineAPMFamily_orthog_of_comm`,
  `affineAPMFamily_six_three_orthog`, `evalQuotComm`, `quotient_comm3_of_nat`.
* Six-block constructor and quotient evaluation:
  `mkAff6`, `mkAff6_spec`, `mkCoord`, `mkActRow`, `dotProduct_list_toFinset`,
  `zmod_cast_eq_natCast`, `zmod6_sub_nat`, `evalAff_quot_val`.
* Fast degree-`2` check-incidence and `8`-cycle walk helpers:
  `evalHZNbVal`, `affineHZ_eq_one_iff_evalHZNbVal`, `evalNatHZ`, `evalHZNbVal_quot_val`,
  `hz_activeChecks_deg_two_of_list`, `hz_deg2_of_evalNatHZ`, `mkCycle8`, `mkCycle8_support`,
  `isCycle_mkCycle8`, `inr_mem_mkCycle8_support_iff`, `connected_tannerSubgraph_of_cycles`.

## Source correspondence

* Supports the concrete APM orthogonality, Tanner graph, and witness verifications in
  Section 3,
  Lemma 4.1, and Section 7 of
  `arXiv:2604.15307v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_15307

open Matrix Finset

/-! ### Affine evaluation and parity-check matrix entries -/

/-- Direct modular affine map `x \mapsto a x + b \pmod P` on `Fin P` for block `u` of `A`
(`isF = true` selects `F_u`, `isF = false` selects `G_u`). -/
@[expose] def evalAff {M P : ℕ} [NeZero M] [NeZero P] (A : AffineAPMFamily M P)
    (isF : Bool) (u : ZMod M) (x : Fin P) : Fin P :=
  let a := if isF then (A.aF u : ZMod P) else (A.aG u : ZMod P)
  let b := if isF then A.bF u else A.bG u
  ⟨(a * (x.val : ZMod P) + b).val, ZMod.val_lt _⟩

/-- Inverse modular affine map `y \mapsto a⁻¹ (y - b) \pmod P` on `Fin P` for block `u` of `A`. -/
@[expose] def evalAffInv {M P : ℕ} [NeZero M] [NeZero P] (A : AffineAPMFamily M P)
    (isF : Bool) (u : ZMod M) (y : Fin P) : Fin P :=
  let aInv : ZMod P :=
    if isF then ((A.aF u)⁻¹ : Units (ZMod P)) else ((A.aG u)⁻¹ : Units (ZMod P))
  let b := if isF then A.bF u else A.bG u
  ⟨(aInv * (y.val : ZMod P) + (-aInv * b)).val, ZMod.val_lt _⟩

/-- Forward permutation evaluation of an `AffineAPMFamily` agrees with `evalAff`. -/
theorem affinePerm_eq_evalAff {M P : ℕ} [NeZero M] [NeZero P]
    (A : AffineAPMFamily M P) (isF : Bool) (u : ZMod M) (x : Fin P) :
    (if isF then A.toAPMFamily.F u else A.toAPMFamily.G u) x = evalAff A isF u x := by
  cases isF <;> { apply Fin.ext; simp [evalAff, val_affinePerm] }

/-- Inverse permutation evaluation of an `AffineAPMFamily` agrees with `evalAffInv`. -/
theorem affinePerm_inv_eq_evalAffInv {M P : ℕ} [NeZero M] [NeZero P]
    (A : AffineAPMFamily M P) (isF : Bool) (u : ZMod M) (y : Fin P) :
    (if isF then (A.toAPMFamily.F u)⁻¹ else (A.toAPMFamily.G u)⁻¹) y = evalAffInv A isF u y := by
  cases isF <;> { apply Fin.ext; simp [evalAffInv, affinePerm_inv, val_affinePerm] }

/-- Entry evaluation of a permutation matrix over `\mathbb{F}_2`. -/
theorem permMatrix_eq_ite {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) (r c : α) :
    σ.permMatrix (ZMod 2) r c = if σ r = c then 1 else 0 := by
  simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]

private lemma permMatrix_mul_apply {α : Type*} [Fintype α] [DecidableEq α]
    (σ τ : Equiv.Perm α) (x y : α) :
    (σ.permMatrix (ZMod 2) * τ.permMatrix (ZMod 2)) x y = if τ (σ x) = y then 1 else 0 := by
  rw [← Matrix.permMatrix_mul, permMatrix_eq_ite, Equiv.Perm.mul_apply]

/-- Equivalence equating `(if a = b then 1 else 0 : ZMod 2) = 1` with `b = a`. -/
theorem ite_one_zero_eq_one_iff {α : Type*} (a b : α) [Decidable (a = b)] :
    (if a = b then (1 : ZMod 2) else 0) = 1 ↔ b = a := by
  by_cases h : a = b <;> simp [h, eq_comm]

/-- Entry `(c, v)` of the active `X` parity-check matrix `H_X` of an `AffineAPMFamily`. -/
theorem affineHX_apply {M P : ℕ} [NeZero M] [NeZero P]
    (A : AffineAPMFamily M P) (J : ℕ) (hJ : J ≤ M) (c : Fin (J * P)) (v : Fin (2 * M * P)) :
    (A.toAPMFamily.toCSSDecomposition J hJ).HX c v =
      let u := (v.divNat.modNat.val : ZMod M) - (c.divNat.val : ZMod M)
      if evalAff A (decide (v.divNat.divNat = 0)) u c.modNat = v.modNat then 1 else 0 := by
  rw [APMFamily.toCSSDecomposition_HX, Matrix.submatrix_apply,
    activeRowEquiv_symm_apply, colEquiv_symm_apply]
  generalize v.divNat.divNat = b
  fin_cases b
  · simpa [APMFamily.HXBlock_apply, permMatrix_eq_ite] using congrArg
      (fun z ↦ if z = v.modNat then (1 : ZMod 2) else 0) (affinePerm_eq_evalAff A true _ c.modNat)
  · simpa [APMFamily.HXBlock_apply, permMatrix_eq_ite] using congrArg
      (fun z ↦ if z = v.modNat then (1 : ZMod 2) else 0)
      (affinePerm_eq_evalAff A false _ c.modNat)

/-- Entry `(c, v)` of the active `Z` parity-check matrix `H_Z` of an `AffineAPMFamily`. -/
theorem affineHZ_apply {M P : ℕ} [NeZero M] [NeZero P]
    (A : AffineAPMFamily M P) (J : ℕ) (hJ : J ≤ M) (c : Fin (J * P)) (v : Fin (2 * M * P)) :
    (A.toAPMFamily.toCSSDecomposition J hJ).HZ c v =
      let u := (c.divNat.val : ZMod M) - (v.divNat.modNat.val : ZMod M)
      if evalAff A (decide (v.divNat.divNat ≠ 0)) u v.modNat = c.modNat then 1 else 0 := by
  rw [APMFamily.toCSSDecomposition_HZ, Matrix.submatrix_apply,
    activeRowEquiv_symm_apply, colEquiv_symm_apply]
  generalize v.divNat.divNat = b
  fin_cases b
  · simpa [APMFamily.HZBlock_apply, Matrix.transpose_apply, permMatrix_eq_ite] using congrArg
      (fun z ↦ if z = c.modNat then (1 : ZMod 2) else 0) (affinePerm_eq_evalAff A false _ v.modNat)
  · simpa [APMFamily.HZBlock_apply, Matrix.transpose_apply, permMatrix_eq_ite] using congrArg
      (fun z ↦ if z = c.modNat then (1 : ZMod 2) else 0) (affinePerm_eq_evalAff A true _ v.modNat)

/-- Entry `(x, y)` of the mixed product `\Psi_r` of an `AffineAPMFamily`. -/
theorem affinePsi_apply {M P : ℕ} [NeZero M] [NeZero P]
    (A : AffineAPMFamily M P) (r : ZMod M) (x y : Fin P) :
    A.toAPMFamily.psi r x y = ∑ u : ZMod M,
      ((if evalAff A false (r - u) (evalAff A true u x) = y then 1 else 0) +
        (if evalAff A true u (evalAff A false (r - u) x) = y then 1 else 0)) := by
  rw [APMFamily.psi_def, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hF := fun a z ↦ by simpa only [↓reduceIte] using affinePerm_eq_evalAff A true a z
  have hG := fun a z ↦ by
    simpa only [Bool.false_eq_true, ↓reduceIte] using affinePerm_eq_evalAff A false a z
  rw [Matrix.add_apply, permMatrix_mul_apply, permMatrix_mul_apply, hF, hG, hG, hF]

/-! ### Commutation criteria for CSS orthogonality -/

/-- Vanishing of `\Psi_r` from blockwise affine commutation congruences at residue `r`. -/
theorem affineAPMFamily_psi_eq_zero_of_comm {M P : ℕ} [NeZero M] [NeZero P]
    (A : AffineAPMFamily M P) (r : ZMod M)
    (hcomm : ∀ u : ZMod M, (A.aF u : ZMod P) * A.bG (r - u) + A.bF u =
      (A.aG (r - u) : ZMod P) * A.bF u + A.bG (r - u)) :
    A.toAPMFamily.psi r = 0 := by
  rw [APMFamily.psi_def]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  rw [AffineAPMFamily.toAPMFamily_F, AffineAPMFamily.toAPMFamily_G, ← affineAPM_def,
    ← affineAPM_def, (affineAPM_comm_iff P _ _ _ _ _ _).mpr (hcomm u)]
  ext i j
  simp only [Matrix.add_apply, Matrix.zero_apply]
  exact CharTwo.add_self_eq_zero _

/-- Active CSS orthogonality `H_X H_Z^{\mathsf T} = 0` for a general `AffineAPMFamily` from
blockwise affine commutation across all active residue differences `k - i`. -/
theorem affineAPMFamily_orthog_of_comm {M P : ℕ} [NeZero M] [NeZero P]
    (A : AffineAPMFamily M P) (J : ℕ) (hJ : J ≤ M)
    (hcomm : ∀ i k : Fin J, ∀ u : ZMod M,
      let r : ZMod M := (k.val : ZMod M) - (i.val : ZMod M)
      (A.aF u : ZMod P) * A.bG (r - u) + A.bF u = (A.aG (r - u) : ZMod P) * A.bF u + A.bG (r - u)) :
    (A.toAPMFamily.toCSSDecomposition J hJ).HX *
      (A.toAPMFamily.toCSSDecomposition J hJ).HZ.transpose = 0 := by
  rw [A.toAPMFamily.toCSSDecomposition_orthog_iff J hJ]
  intro r hr
  obtain ⟨i, k, rfl⟩ := (mem_activeResidues_iff M J r).mp hr
  exact affineAPMFamily_psi_eq_zero_of_comm A _ (hcomm i k)

/-- Active CSS orthogonality `H_X H_Z^{\mathsf T} = 0` in the `(3, 12)` (`M = 6, J = 3`)
template from affine commutation at all residues `r \ne 3` in `\mathbb{Z}_6`. -/
theorem affineAPMFamily_six_three_orthog {P : ℕ} [NeZero P] (A : AffineAPMFamily 6 P)
    (hcomm : ∀ r : ZMod 6, r ≠ 3 → ∀ u : ZMod 6,
      (A.aF u : ZMod P) * A.bG (r - u) + A.bF u = (A.aG (r - u) : ZMod P) * A.bF u + A.bG (r - u)) :
    (A.toAPMFamily.toCSSDecomposition 3 (by decide)).HX *
      (A.toAPMFamily.toCSSDecomposition 3 (by decide)).HZ.transpose = 0 :=
  A.toAPMFamily.toCSSDecomposition_orthog_of_psi_ne_three
    fun r hr ↦ affineAPMFamily_psi_eq_zero_of_comm A r (hcomm r hr)

/-! ### Tanner `8`-cycle walk and subgraph connectivity helpers -/

/-- Construct an `8`-step closed walk in `tannerGraph H` from eight verified edges. -/
@[expose] def mkCycle8 {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (u₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ : Fin m ⊕ Fin n)
    (h₀ : (tannerGraph H).Adj u₀ u₁) (h₁ : (tannerGraph H).Adj u₁ u₂)
    (h₂ : (tannerGraph H).Adj u₂ u₃) (h₃ : (tannerGraph H).Adj u₃ u₄)
    (h₄ : (tannerGraph H).Adj u₄ u₅) (h₅ : (tannerGraph H).Adj u₅ u₆)
    (h₆ : (tannerGraph H).Adj u₆ u₇) (h₇ : (tannerGraph H).Adj u₇ u₀) :
    (tannerGraph H).Walk u₀ u₀ :=
  .cons h₀ (.cons h₁ (.cons h₂ (.cons h₃ (.cons h₄ (.cons h₅ (.cons h₆ (.cons h₇ .nil)))))))

/-- Support of `mkCycle8` as an explicit 9-element vertex list. -/
theorem mkCycle8_support {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (u₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ : Fin m ⊕ Fin n)
    (h₀ : (tannerGraph H).Adj u₀ u₁) (h₁ : (tannerGraph H).Adj u₁ u₂)
    (h₂ : (tannerGraph H).Adj u₂ u₃) (h₃ : (tannerGraph H).Adj u₃ u₄)
    (h₄ : (tannerGraph H).Adj u₄ u₅) (h₅ : (tannerGraph H).Adj u₅ u₆)
    (h₆ : (tannerGraph H).Adj u₆ u₇) (h₇ : (tannerGraph H).Adj u₇ u₀) :
    (mkCycle8 H u₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇).support =
      [u₀, u₁, u₂, u₃, u₄, u₅, u₆, u₇, u₀] :=
  rfl

/-- `mkCycle8` is a simple `8`-cycle whenever its eight vertices are pairwise distinct. -/
theorem isCycle_mkCycle8 {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (u₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ : Fin m ⊕ Fin n)
    (h₀ : (tannerGraph H).Adj u₀ u₁) (h₁ : (tannerGraph H).Adj u₁ u₂)
    (h₂ : (tannerGraph H).Adj u₂ u₃) (h₃ : (tannerGraph H).Adj u₃ u₄)
    (h₄ : (tannerGraph H).Adj u₄ u₅) (h₅ : (tannerGraph H).Adj u₅ u₆)
    (h₆ : (tannerGraph H).Adj u₆ u₇) (h₇ : (tannerGraph H).Adj u₇ u₀)
    (hnodup : [u₀, u₁, u₂, u₃, u₄, u₅, u₆, u₇].Nodup) :
    (mkCycle8 H u₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇).IsCycle ∧
      (mkCycle8 H u₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇).length = 8 := by
  refine ⟨?_, rfl⟩
  let q := SimpleGraph.Walk.cons h₁ (.cons h₂ (.cons h₃ (.cons h₄ (.cons h₅ (.cons h₆
    (.cons h₇ .nil))))))
  change (SimpleGraph.Walk.cons h₀ q).IsCycle
  rw [SimpleGraph.Walk.cons_isCycle_iff q h₀, SimpleGraph.Walk.isPath_def]
  simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
    not_or, not_false_eq_true, and_true] at hnodup
  rcases hnodup with ⟨⟨h01, h02, h03, h04, h05, h06, h07⟩, ⟨h12, h13, h14, h15, h16, h17⟩,
    ⟨h23, h24, h25, h26, h27⟩, ⟨h34, h35, h36, h37⟩, ⟨h45, h46, h47⟩, ⟨h56, h57⟩, h67⟩
  refine ⟨?_, ?_⟩
  · simp only [q, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons,
      List.nodup_nil, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true]
    exact ⟨⟨h12, h13, h14, h15, h16, h17, Ne.symm h01⟩,
      ⟨h23, h24, h25, h26, h27, Ne.symm h02⟩,
      ⟨h34, h35, h36, h37, Ne.symm h03⟩, ⟨h45, h46, h47, Ne.symm h04⟩,
      ⟨h56, h57, Ne.symm h05⟩, ⟨h67, Ne.symm h06⟩, Ne.symm h07⟩
  · simp only [q, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Sym2.eq_iff, not_or, not_and]
    exact ⟨⟨fun h _ ↦ h01 h, fun h _ ↦ h02 h⟩, ⟨fun h _ ↦ h02 h, fun h _ ↦ h03 h⟩,
      ⟨fun h _ ↦ h03 h, fun h _ ↦ h04 h⟩, ⟨fun h _ ↦ h04 h, fun h _ ↦ h05 h⟩,
      ⟨fun h _ ↦ h05 h, fun h _ ↦ h06 h⟩, ⟨fun h _ ↦ h06 h, fun h _ ↦ h07 h⟩,
      ⟨fun h _ ↦ h07 h, fun _ h ↦ h17 h⟩⟩

/-- Variable-node support membership for an alternating `8`-cycle starting at a variable node. -/
theorem inr_mem_mkCycle8_support_iff {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (v₀ : Fin n) (c₀ : Fin m) (v₁ : Fin n) (c₁ : Fin m)
    (v₂ : Fin n) (c₂ : Fin m) (v₃ : Fin n) (c₃ : Fin m)
    (h₀ : (tannerGraph H).Adj (.inr v₀) (.inl c₀))
    (h₁ : (tannerGraph H).Adj (.inl c₀) (.inr v₁))
    (h₂ : (tannerGraph H).Adj (.inr v₁) (.inl c₁))
    (h₃ : (tannerGraph H).Adj (.inl c₁) (.inr v₂))
    (h₄ : (tannerGraph H).Adj (.inr v₂) (.inl c₂))
    (h₅ : (tannerGraph H).Adj (.inl c₂) (.inr v₃))
    (h₆ : (tannerGraph H).Adj (.inr v₃) (.inl c₃))
    (h₇ : (tannerGraph H).Adj (.inl c₃) (.inr v₀))
    (v : Fin n) :
    Sum.inr v ∈ (mkCycle8 H (.inr v₀) (.inl c₀) (.inr v₁) (.inl c₁) (.inr v₂) (.inl c₂)
      (.inr v₃) (.inl c₃) h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇).support ↔ v ∈ [v₀, v₁, v₂, v₃] := by
  change Sum.inr v ∈ [.inr v₀, .inl c₀, .inr v₁, .inl c₁, .inr v₂, .inl c₂, .inr v₃, .inl c₃,
    .inr v₀] ↔ _
  simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq, reduceCtorEq, false_or]
  tauto

/-- A Tanner subgraph `S \cup \Gamma(S)` generated by an overlapping sequence of nontrivial closed
walks is connected. -/
theorem connected_tannerSubgraph_of_cycles {m n k : ℕ}
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) (S : Finset (Fin n))
    (v₀ : Fin (k + 1) → Fin m ⊕ Fin n)
    (p : ∀ t : Fin (k + 1), (tannerGraph H).Walk (v₀ t) (v₀ t)) (hne : ∀ t, ¬ (p t).Nil)
    (hoverlap : ∀ (t : ℕ) (ht : t + 1 ≤ k),
      ∃ u, u ∈ (p ⟨t + 1, Nat.lt_succ_of_le ht⟩).support ∧
        ∃ j : Fin (k + 1), j.val ≤ t ∧ u ∈ (p j).support)
    (hSdef : S = Finset.univ.filter fun v ↦ ∃ t, Sum.inr v ∈ (p t).support) :
    ((tannerGraph H).induce (tannerSubgraphVertices H S)).Connected := by
  let V₀ := tannerSubgraphVertices H S
  let G₀ := (tannerGraph H).induce V₀
  have hsub : ∀ t v, Sum.inr v ∈ (p t).support → v ∈ S := fun t v hv ↦
    by rw [hSdef, Finset.mem_filter]; exact ⟨Finset.mem_univ v, t, hv⟩
  have hp_sub : ∀ (t : Fin (k + 1)) {u}, u ∈ (p t).support → u ∈ V₀ := fun t {u} hu ↦ by
    rcases u with c | v
    · rw [mem_tannerSubgraphVertices_inl, mem_activeChecks_iff]
      obtain ⟨c' | v, hy, hadj⟩ := SimpleGraph.adj_of_mem_walk_support (p t) (hne t) hu
      · exact (not_tannerGraph_adj_inl_inl H c c' hadj).elim
      · exact ⟨v, hsub t v hy, hadj⟩
    · exact (mem_tannerSubgraphVertices_inr H S v).mpr (hsub t v hu)
  have hreach : ∀ (t : Fin (k + 1)) {x y} (hx : x ∈ (p t).support) (hy : y ∈ (p t).support),
      G₀.Reachable ⟨x, hp_sub t hx⟩ ⟨y, hp_sub t hy⟩ := fun t _ _ hx hy ↦
    ((p t).induce V₀ fun _ hz ↦ hp_sub t hz).reachable_of_mem_support
      (by simpa using hx) (by simpa using hy)
  let root : V₀ := ⟨v₀ 0, hp_sub 0 (SimpleGraph.Walk.start_mem_support (p 0))⟩
  have hchain : ∀ (t : ℕ) (ht : t < k + 1) {u} (hu : u ∈ (p ⟨t, ht⟩).support),
      G₀.Reachable root ⟨u, hp_sub ⟨t, ht⟩ hu⟩ := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht u hu
      cases t with
      | zero => exact hreach ⟨0, ht⟩ (SimpleGraph.Walk.start_mem_support (p ⟨0, ht⟩)) hu
      | succ t' =>
        obtain ⟨w, hw_next, j, hjle, hw_prev⟩ := hoverlap t' (Nat.lt_succ_iff.mp ht)
        exact (ih j.val (Nat.lt_succ_of_le hjle) j.isLt hw_prev).trans
          (hreach ⟨t' + 1, ht⟩ hw_next hu)
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨root, fun ⟨x, hx⟩ ↦ ?_⟩
  rcases x with c | v
  · obtain ⟨v, hvS, hcv⟩ := (mem_activeChecks_iff H S c).mp
      ((mem_tannerSubgraphVertices_inl H S c).mp hx)
    obtain ⟨_, t, hvt⟩ := Finset.mem_filter.mp (hSdef ▸ hvS)
    exact (hchain t.val t.isLt hvt).trans (by exact hcv : G₀.Adj _ _).reachable
  · obtain ⟨_, t, hvt⟩ :=
      Finset.mem_filter.mp (hSdef ▸ (mem_tannerSubgraphVertices_inr H S v).mp hx)
    exact hchain t.val t.isLt hvt

/-! ### `(3, 12)` constructors, quotient checks, and degree-`2` support tests -/

/-- Construct an `AffineAPMFamily 6 P` from `6`-element natural-number parameter tables and
verified modular inverses. -/
@[expose] def mkAff6 (P : ℕ) [NeZero P] (aF aFInv bF aG aGInv bG : Fin 6 → ℕ)
    (hF : ∀ u : Fin 6, (aF u : ZMod P) * aFInv u = 1)
    (hG : ∀ u : Fin 6, (aG u : ZMod P) * aGInv u = 1) : AffineAPMFamily 6 P where
  aF u := Units.mkOfMulEqOne (aF ⟨u.val, ZMod.val_lt u⟩)
    (aFInv ⟨u.val, ZMod.val_lt u⟩) (hF ⟨u.val, ZMod.val_lt u⟩)
  bF u := (bF ⟨u.val, ZMod.val_lt u⟩ : ZMod P)
  aG u := Units.mkOfMulEqOne (aG ⟨u.val, ZMod.val_lt u⟩)
    (aGInv ⟨u.val, ZMod.val_lt u⟩) (hG ⟨u.val, ZMod.val_lt u⟩)
  bG u := (bG ⟨u.val, ZMod.val_lt u⟩ : ZMod P)

/-- Parameter recovery lemma for `mkAff6` when all entries are `< P`. -/
theorem mkAff6_spec {P : ℕ} [NeZero P] (aF aFInv bF aG aGInv bG : Fin 6 → ℕ)
    (hF : ∀ u : Fin 6, (aF u : ZMod P) * aFInv u = 1)
    (hG : ∀ u : Fin 6, (aG u : ZMod P) * aGInv u = 1)
    (hlt : ∀ u : Fin 6, aF u < P ∧ bF u < P ∧ aG u < P ∧ bG u < P) (u : Fin 6) :
    ((mkAff6 P aF aFInv bF aG aGInv bG hF hG).aF (u.val : ZMod 6) : ZMod P).val = aF u ∧
    ((mkAff6 P aF aFInv bF aG aGInv bG hF hG).bF (u.val : ZMod 6)).val = bF u ∧
    ((mkAff6 P aF aFInv bF aG aGInv bG hF hG).aG (u.val : ZMod 6) : ZMod P).val = aG u ∧
    ((mkAff6 P aF aFInv bF aG aGInv bG hF hG).bG (u.val : ZMod 6)).val = bG u := by
  rcases hlt u with ⟨h1, h2, h3, h4⟩
  simp [mkAff6, ZMod.val_natCast, Nat.mod_eq_of_lt, h1, h2, h3, h4]

/-- Pair-to-linear column coordinate `c B + t` inside `Fin (2 * 6 * B)`. -/
@[expose] def mkCoord (B : ℕ) (c : Fin (2 * 6)) (t : Fin B) : Fin (2 * 6 * B) :=
  ⟨c.val * B + t.val, Nat.lt_of_lt_of_le
    ((Nat.succ_mul c.val B).symm ▸ Nat.add_lt_add_left t.isLt (c.val * B))
    (Nat.mul_le_mul_right B c.isLt)⟩

/-- Pair-to-linear active check-row coordinate `i B + r` inside `Fin (J * B)`. -/
@[expose] def mkActRow (J B : ℕ) (i : Fin J) (r : Fin B) : Fin (J * B) :=
  ⟨i.val * B + r.val, Nat.lt_of_lt_of_le
    ((Nat.succ_mul i.val B).symm ▸ Nat.add_lt_add_left r.isLt (i.val * B))
    (Nat.mul_le_mul_right B i.isLt)⟩

/-- Dot product of a nodup list's indicator vector with `w` equals the sum of `w` over the list. -/
theorem dotProduct_list_toFinset {n : ℕ} {l : List (Fin n)} (hnodup : l.Nodup)
    (w : Fin n → ZMod 2) : dotProduct (indicatorVec l.toFinset) w = (l.map w).sum := by
  rw [dotProduct_indicatorVec_left, List.sum_toFinset _ hnodup]

/-- Modular subtraction `(a - b) mod 6` for `a, b < 6`. -/
theorem zmod6_sub_nat (a b : ℕ) (ha : a < 6) (hb : b < 6) :
    ((a : ZMod 6) - (b : ZMod 6)).val = (a + 6 - b) % 6 := by
  have h1 : (a : ZMod 6) - (b : ZMod 6) = (((a + 6 - b : ℕ)) : ZMod 6) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, show ((6 : ℕ) : ZMod 6) = 0 by decide, add_zero]
  rw [h1, ZMod.val_natCast]

/-- Cast from `ZMod P` to `ZMod Q` when `P = m * Q` equals natural reduction of `.val`. -/
theorem zmod_cast_eq_natCast {P m Q : ℕ} [NeZero P] (hP : P = m * Q) (x : ZMod P) :
    (ZMod.cast x : ZMod Q) = (x.val : ZMod Q) := by
  let f : ZMod P →+* ZMod Q := ZMod.castHom (hP ▸ dvd_mul_left Q m) (ZMod Q)
  change f x = (x.val : ZMod Q)
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  exact map_natCast f x.val

/-- Evaluate `evalAff` on a modulo-`Q` quotient family from natural-number parameter tables. -/
theorem evalAff_quot_val {P m Q : ℕ} [NeZero P] [NeZero Q]
    (A : AffineAPMFamily 6 P) (hP : P = m * Q) (aF bF aG bG : Fin 6 → ℕ)
    (hspec : ∀ u : Fin 6, (A.aF (u.val : ZMod 6) : ZMod P).val = aF u ∧
      (A.bF (u.val : ZMod 6)).val = bF u ∧ (A.aG (u.val : ZMod 6) : ZMod P).val = aG u ∧
      (A.bG (u.val : ZMod 6)).val = bG u) (isF : Bool) (u : ZMod 6) (x : Fin Q) :
    (evalAff (A.quotient m Q hP) isF u x).val =
      let uf : Fin 6 := ⟨u.val, ZMod.val_lt u⟩
      if isF then (aF uf * x.val + bF uf) % Q else (aG uf * x.val + bG uf) % Q := by
  let uf : Fin 6 := ⟨u.val, ZMod.val_lt u⟩
  have hu : u = (uf.val : ZMod 6) := (ZMod.natCast_zmod_val u).symm
  cases isF <;> {
    simp only [evalAff, Bool.false_eq_true, ↓reduceIte, AffineAPMFamily.quotient_aF,
      AffineAPMFamily.quotient_bF, AffineAPMFamily.quotient_aG, AffineAPMFamily.quotient_bG,
      zmod_cast_eq_natCast hP]
    rw [hu]
    first | rw [(hspec uf).1, (hspec uf).2.1] | rw [(hspec uf).2.2.1, (hspec uf).2.2.2]
    rw [← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast]
    simp [uf] }

/-- Decidable check for modulo-`Q` commutation at residue `3 \in \mathbb{Z}_6` from natural
parameter tables. -/
@[expose] def evalQuotComm (Q : ℕ) (aF bF aG bG : Fin 6 → ℕ) : Bool :=
  (List.finRange 6).all fun u ↦
    let r : Fin 6 := ⟨(9 - u.val) % 6, Nat.mod_lt _ (by decide)⟩
    decide (((aF u % Q) * (bG r % Q) + bF u % Q) % Q =
      ((aG r % Q) * (bF u % Q) + bG r % Q) % Q)

private lemma zmod6_three_sub_coe (u : ZMod 6) :
    (3 : ZMod 6) - u =
      ((⟨(9 - u.val) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6).val : ZMod 6) := by
  fin_cases u <;> decide

/-- Convert a passing `evalQuotComm` check into the modulo-`Q` affine commutation law at residue
`3 \in \mathbb{Z}_6`. -/
theorem quotient_comm3_of_nat {P m Q : ℕ} [NeZero P] [NeZero Q]
    (A : AffineAPMFamily 6 P) (hP : P = m * Q) (aF bF aG bG : Fin 6 → ℕ)
    (hspec : ∀ u : Fin 6, (A.aF (u.val : ZMod 6) : ZMod P).val = aF u ∧
      (A.bF (u.val : ZMod 6)).val = bF u ∧ (A.aG (u.val : ZMod 6) : ZMod P).val = aG u ∧
      (A.bG (u.val : ZMod 6)).val = bG u) (h : evalQuotComm Q aF bF aG bG = true) :
    ∀ u : ZMod 6, ((A.quotient m Q hP).aF u : ZMod Q) * (A.quotient m Q hP).bG (3 - u) +
        (A.quotient m Q hP).bF u = ((A.quotient m Q hP).aG (3 - u) : ZMod Q) *
        (A.quotient m Q hP).bF u + (A.quotient m Q hP).bG (3 - u) := fun u ↦ by
  let u' : Fin 6 := ⟨u.val, ZMod.val_lt u⟩
  let r' : Fin 6 := ⟨(9 - u.val) % 6, Nat.mod_lt _ (by decide)⟩
  have hu : u = (u'.val : ZMod 6) := (ZMod.natCast_zmod_val u).symm
  have hr2 : (3 : ZMod 6) - (u'.val : ZMod 6) = (r'.val : ZMod 6) := hu ▸ zmod6_three_sub_coe u
  simp only [AffineAPMFamily.quotient_aF, AffineAPMFamily.quotient_bF,
    AffineAPMFamily.quotient_aG, AffineAPMFamily.quotient_bG, zmod_cast_eq_natCast hP]
  rw [hu, hr2, (hspec u').1, (hspec u').2.1, (hspec r').2.2.1, (hspec r').2.2.2]
  apply (ZMod.val_injective Q).eq_iff.mp
  simpa [r', u', ZMod.val_add, ZMod.val_mul, ZMod.val_natCast, Nat.add_mod, Nat.mul_mod] using
    of_decide_eq_true (List.all_eq_true.mp h u' (List.mem_finRange u'))

/-- Neighbor check-offset function for `H_Z` in block row `i` and variable `v`. -/
@[expose] def evalHZNbVal {M P : ℕ} [NeZero M] [NeZero P]
    (A : AffineAPMFamily M P) {J : ℕ} (i : Fin J) (v : Fin (2 * M * P)) : Fin P :=
  evalAff A (decide (v.val / P / M ≠ 0))
    ((i.val : ZMod M) - ((v.val / P % M : ℕ) : ZMod M)) ⟨v.val % P, Nat.mod_lt _ (NeZero.pos P)⟩

/-- `H_Z c v = 1` iff the check offset `c.modNat` matches `evalHZNbVal`. -/
theorem affineHZ_eq_one_iff_evalHZNbVal {M P : ℕ} [NeZero M] [NeZero P]
    (A : AffineAPMFamily M P) (J : ℕ) (hJ : J ≤ M) (c : Fin (J * P)) (v : Fin (2 * M * P)) :
    (A.toAPMFamily.toCSSDecomposition J hJ).HZ c v = 1 ↔ c.modNat = evalHZNbVal A c.divNat v := by
  rw [affineHZ_apply A J hJ c v]
  have hev : evalAff A (decide (v.divNat.divNat ≠ 0))
      ((c.divNat.val : ZMod M) - (v.divNat.modNat.val : ZMod M)) v.modNat =
      evalHZNbVal A c.divNat v := Fin.ext rfl
  dsimp only
  rw [hev]
  exact ite_one_zero_eq_one_iff _ _

/-- Natural-number neighbor check-offset formula for `(3, 12)` `H_Z` on block length `P` modulo
`Q`. -/
@[expose] def evalNatHZ (P Q : ℕ) (aF bF aG bG : Fin 6 → ℕ) (i v : ℕ) : ℕ :=
  let blk := v / P
  let uf : Fin 6 := ⟨(i + 6 - blk % 6) % 6, Nat.mod_lt _ (by decide)⟩
  if blk / 6 = 0 then (aG uf * (v % P) + bG uf) % Q else (aF uf * (v % P) + bF uf) % Q

/-- Agreement of `evalHZNbVal` on a quotient family with `evalNatHZ`. -/
theorem evalHZNbVal_quot_val {P m Q : ℕ} [NeZero P] [NeZero Q]
    (A : AffineAPMFamily 6 P) (hP : P = m * Q) (aF bF aG bG : Fin 6 → ℕ)
    (hspec : ∀ u : Fin 6, (A.aF (u.val : ZMod 6) : ZMod P).val = aF u ∧
      (A.bF (u.val : ZMod 6)).val = bF u ∧ (A.aG (u.val : ZMod 6) : ZMod P).val = aG u ∧
      (A.bG (u.val : ZMod 6)).val = bG u) (i : Fin 3) (v : Fin (2 * 6 * Q)) :
    (evalHZNbVal (A.quotient m Q hP) i v).val = evalNatHZ Q Q aF bF aG bG i.val v.val := by
  let u : ZMod 6 := (i.val : ZMod 6) - ((v.val / Q % 6 : ℕ) : ZMod 6)
  have huf : (⟨u.val, ZMod.val_lt u⟩ : Fin 6) =
      ⟨(i.val + 6 - v.val / Q % 6) % 6, Nat.mod_lt _ (by decide)⟩ :=
    Fin.ext (zmod6_sub_nat i.val (v.val / Q % 6) (by omega) (Nat.mod_lt _ (by decide)))
  change (evalAff (A.quotient m Q hP) (decide (v.val / Q / 6 ≠ 0)) u
    ⟨v.val % Q, Nat.mod_lt _ (NeZero.pos Q)⟩).val = _
  rw [evalAff_quot_val A hP aF bF aG bG hspec, huf]
  dsimp only [evalNatHZ]
  by_cases h0 : v.val / Q / 6 = 0 <;> simp [h0]

/-- When every active neighbor check around a nodup support list `l` meets `l` twice, every active
check degree is `2`, the odd boundary is empty, and `H_Z *ᵥ \mathbf{1}_l = 0`. -/
theorem hz_activeChecks_deg_two_of_list {M P : ℕ} [NeZero M] [NeZero P]
    (A : AffineAPMFamily M P) (J : ℕ) (hJ : J ≤ M)
    (l : List (Fin (2 * M * P))) (hnodup : l.Nodup)
    (hdeg : ∀ v ∈ l, ∀ i : Fin J,
      (l.filter fun w ↦ decide (evalHZNbVal A i v = evalHZNbVal A i w)).length = 2) :
    (∀ c ∈ activeChecks (A.toAPMFamily.toCSSDecomposition J hJ).HZ l.toFinset,
      checkDegIn (A.toAPMFamily.toCSSDecomposition J hJ).HZ l.toFinset c = 2) ∧
    oddBoundary (A.toAPMFamily.toCSSDecomposition J hJ).HZ l.toFinset = ∅ ∧
    (A.toAPMFamily.toCSSDecomposition J hJ).HZ *ᵥ indicatorVec l.toFinset = 0 := by
  let H := (A.toAPMFamily.toCSSDecomposition J hJ).HZ
  have hall : ∀ c ∈ activeChecks H l.toFinset, checkDegIn H l.toFinset c = 2 := fun c hc ↦ by
    obtain ⟨v, hvS, hcv⟩ := (mem_activeChecks_iff H l.toFinset c).mp hc
    have hcmod := (affineHZ_eq_one_iff_evalHZNbVal A J hJ c v).mp hcv
    have hfilt : (l.toFinset.filter fun w ↦ H c w = 1) = (l.filter fun w ↦
        decide (evalHZNbVal A c.divNat v = evalHZNbVal A c.divNat w)).toFinset := by
      ext w
      simp only [H, Finset.mem_filter, List.mem_toFinset, List.mem_filter,
        decide_eq_true_eq, affineHZ_eq_one_iff_evalHZNbVal, hcmod]
    rw [checkDegIn_def, hfilt, List.toFinset_card_of_nodup (hnodup.filter _)]
    exact hdeg v (List.mem_toFinset.mp hvS) c.divNat
  have hbd : oddBoundary H l.toFinset = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun c hc ↦ by
    rw [oddBoundary_def, Finset.mem_filter] at hc
    have h2 := hall c hc.1
    omega
  exact ⟨hall, hbd, by rw [mulVec_indicatorVec_eq_oddBoundary, hbd, indicatorVec_empty]⟩

/-- Decidable degree-`2` check certificate for `H_Z` on a modulo-`Q` quotient support list. -/
theorem hz_deg2_of_evalNatHZ {P m Q : ℕ} [NeZero P] [NeZero Q]
    (A : AffineAPMFamily 6 P) (hP : P = m * Q) (aF bF aG bG : Fin 6 → ℕ)
    (hspec : ∀ u : Fin 6, (A.aF (u.val : ZMod 6) : ZMod P).val = aF u ∧
      (A.bF (u.val : ZMod 6)).val = bF u ∧ (A.aG (u.val : ZMod 6) : ZMod P).val = aG u ∧
      (A.bG (u.val : ZMod 6)).val = bG u) (l : List (Fin (2 * 6 * Q))) (hnodup : l.Nodup)
    (hall : (l.all fun v ↦ (List.finRange 3).all fun i ↦ decide ((l.filter fun w ↦
      decide (evalNatHZ Q Q aF bF aG bG i.val v.val =
        evalNatHZ Q Q aF bF aG bG i.val w.val)).length = 2)) = true) :
    (∀ c ∈ activeChecks ((A.quotient m Q hP).toAPMFamily.toCSSDecomposition 3 (by decide)).HZ
      l.toFinset, checkDegIn ((A.quotient m Q hP).toAPMFamily.toCSSDecomposition 3 (by decide)).HZ
        l.toFinset c = 2) ∧
    oddBoundary ((A.quotient m Q hP).toAPMFamily.toCSSDecomposition 3 (by decide)).HZ
      l.toFinset = ∅ ∧
    ((A.quotient m Q hP).toAPMFamily.toCSSDecomposition 3 (by decide)).HZ *ᵥ
      indicatorVec l.toFinset = 0 := by
  refine hz_activeChecks_deg_two_of_list (A.quotient m Q hP) 3 (by decide) l hnodup fun v hv i ↦ ?_
  have hcong : ∀ w : Fin (2 * 6 * Q),
      decide (evalHZNbVal (A.quotient m Q hP) i v = evalHZNbVal (A.quotient m Q hP) i w) =
      decide (evalNatHZ Q Q aF bF aG bG i.val v.val =
        evalNatHZ Q Q aF bF aG bG i.val w.val) := fun w ↦ Bool.eq_iff_iff.mpr (by
    simp only [decide_eq_true_eq, Fin.ext_iff, evalHZNbVal_quot_val A hP aF bF aG bG hspec i])
  simpa [hcong] using
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hall v hv) i (List.mem_finRange i))

end Papers.arxiv_2604_15307

end
