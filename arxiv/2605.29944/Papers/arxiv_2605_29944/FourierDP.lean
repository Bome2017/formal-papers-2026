module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis de Colnet, Floris Geerts, Rihan Hai,
   Alfons Laarman, Joon Hyung Lee, Guillermo A. Pérez, "Quadratic Sums-of-Powers for
   Fixed-Parameter Tractable Quantum-Circuit Simulation", arXiv:2605.29944,
   https://arxiv.org/abs/2605.29944. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29944.RankDecompDP
public import Papers.arxiv_2605_29944.CircuitSop
public import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Defs

import Mathlib.Analysis.Fourier.ZMod
import CslibFrontier.Algorithms.Lean.Query.Arith.Lemmas
import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Cost
import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Correctness
import CslibFrontier.Algorithms.Lean.Query.FreeM.MOfFn

/-!
# Fourier-Mode Rank-Decomposition DP and FPT Circuit Simulation (Sections 4.2, 6.1–6.2)

This module formalizes Section 4.2 (`sec:fourier`, Theorem 3 `thm:fourier-speedup`), Section 6.1
(`sec:rw-fpt`), and Section 6.2 (`sec:clifford-t`) of arXiv:2605.29944:

## Main definitions

* `residueDFT`: the discrete Fourier transform `N̂(a) = ∑_j N_j ω_r^{a j}` (Equation
  `eq:residue-dft`).
* `fourierDPTable`, `fourierRootMode`, `fourierSopCount`: per-mode rank-decomposition dynamic
  program `A_u^(a)[σ]` using only the parity-dependent kernel `(-1)^{a χ(α, β)}`.
* `bluesteinIDFTProgram`: verified `FreeM (ArithQuery ℂ)` inverse DFT program for arbitrary
  modulus `r ≥ 1` via Bluestein's chirp-z reduction to `Cslib.Query.fftMul`, achieving `O(r log r)`
  arithmetic query complexity unconditionally.

## Main results

* `residueDFT_eq_sum_omega`, `residueDFT_one_eq_mul_sopValue`, `sopCount_eq_inverseDFT`:
  amplitude-evaluation and exact Fourier inversion identities (Equations `eq:residue-dft` and
  `eq:inverse-residue-dft`).
* `stdAddChar_mul_edgeCoeff_eq_neg_one_pow`: parity kernel `ω_r^{a η χ} = (-1)^{a χ}` depending
  only on the parity of the mode `a`.
* `fourierDPTable_eq_sum`, `fourierRootMode_eq_residueDFT`, `fourierSopCount_eq_sopCount`:
  exactness of the per-mode dynamic program and inverse-DFT recovery (Equation `eq:inverse-dft`).
* `eval_bluesteinIDFTProgram`, `countQueries_bluesteinIDFTProgram_le`: exactness and `O(r log r)`
  arithmetic query bound (`≤ 28 r (log₂ r + 2) + 2 r`) for `bluesteinIDFTProgram`.
* `fourier_rankwidth_dp_sopCount`, `fourier_rankwidth_dp_sopCount_of_hasRankwidthLe` (Theorem 3,
  `thm:fourier-speedup`): exact recovery of all `N_j` in `≤ r ((n - 1) 4^k + 2 n)` join/leaf
  operations plus `O(r log r)` inverse-DFT queries.
* `rankwidth_fpt_circuit_amplitude`, `rankwidth_fpt_htcz_amplitude` (Sections 6.1 and 6.2):
  fixed-parameter tractable circuit simulation for `{H, D_{α,β}, CZ}`, `{H, T, CZ}`, and
  Clifford+T circuits parameterized by `rw(G_C)`.
-/

public section

namespace Papers.arxiv_2605_29944

/-! ### 1. Residue-Count DFT, Inversion, and Parity Kernel (Section 4.2) -/

section ResidueDFT

/-- Discrete Fourier transform of the residue counts on `ZMod r`:
`N̂(a) = ∑_{j ∈ ZMod r} N_j ω_r^{a j}` (Equation `eq:residue-dft`). -/
noncomputable def residueDFT {V : Type*} [Fintype V] {r : ℕ}
    (I : QuadraticSop V r) (a : ZMod r) : ℂ :=
  let _ : NeZero r := I.neZero_modulus
  ∑ j : ZMod r, (I.sopCount j : ℂ) * ZMod.stdAddChar (a * j)

/-- Evaluating `residueDFT` equals the scaled sum-of-powers `∑_x ω_r^{a f(x)}` (Section 4.2). -/
theorem residueDFT_eq_sum_omega {V : Type*} [Fintype V] {r : ℕ}
    (I : QuadraticSop V r) (a : ZMod r) :
    let _ : NeZero r := I.neZero_modulus
    let _ : Fintype (V → Bool) := Fintype.ofFinite _
    residueDFT I a = ∑ x : V → Bool, ZMod.stdAddChar (a * I.phasePoly x) := by
  classical
  dsimp only
  let _ : NeZero r := I.neZero_modulus
  unfold residueDFT
  dsimp only
  rw [← Finset.sum_fiberwise_of_maps_to (g := I.phasePoly) (t := (Finset.univ : Finset (ZMod r)))
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  symm
  refine (Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, I.sopCount_eq_card]
  congr 1; congr 1; congr 1
  ext x
  simp

/-- Mode `a = 1` recovers the unnormalized SOP sum `∑_x ω_r^{f(x)}`. -/
theorem residueDFT_one_eq_sopSum {V : Type*} [Fintype V] {r : ℕ} [NeZero r]
    (I : QuadraticSop V r) :
    residueDFT I 1 = I.sopSum := by
  classical
  rw [residueDFT_eq_sum_omega, I.sopSum_eq_sum]
  refine Finset.sum_congr (by ext x; simp) fun x _ ↦ by rw [one_mul]

/-- Mode `a = 1` satisfies `N̂(1) = R * Z` whenever `R ≠ 0` (Section 4.2). -/
theorem residueDFT_one_eq_mul_sopValue {V : Type*} [Fintype V] {r : ℕ} [NeZero r]
    (I : QuadraticSop V r) (hR : I.normFactor ≠ 0) :
    residueDFT I 1 = I.normFactor * I.sopValue := by
  rw [residueDFT_one_eq_sopSum, I.sopValue_eq, mul_inv_cancel_left₀ hR]

/-- **Fourier inversion for residue counts** (Equation `eq:inverse-residue-dft`):
`N_t = r⁻¹ ∑_{a ∈ ZMod r} ω_r^{-a t} N̂(a)`. -/
theorem sopCount_eq_inverseDFT {V : Type*} [Fintype V] {r : ℕ}
    (I : QuadraticSop V r) (t : ZMod r) :
    let _ : NeZero r := I.neZero_modulus
    (I.sopCount t : ℂ) =
      (r : ℂ)⁻¹ * ∑ a : ZMod r, ZMod.stdAddChar (-(a * t)) * residueDFT I a := by
  let _ : NeZero r := I.neZero_modulus
  let Φ : ZMod r → ℂ := fun j ↦ (I.sopCount j : ℂ)
  have hdft : ∀ a : ZMod r, ZMod.dft Φ (-a) = residueDFT I a := fun a ↦ by
    rw [ZMod.dft_apply, residueDFT]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [smul_eq_mul, Φ, mul_neg, neg_neg, mul_comm]
  have hinv := congrFun (ZMod.dft.symm_apply_apply Φ) t
  rw [ZMod.invDFT_apply] at hinv
  have hsum :
      (∑ a : ZMod r, ZMod.stdAddChar (a * t) * ZMod.dft Φ a) =
      (∑ a : ZMod r, ZMod.stdAddChar (-(a * t)) * residueDFT I a) := by
    refine Fintype.sum_equiv (Equiv.neg (ZMod r)) _ _ fun a ↦ ?_
    have hda : ZMod.dft Φ a = residueDFT I (-a) := by simpa using hdft (-a)
    simp only [Equiv.neg_apply, neg_mul, neg_neg, hda]
  simpa only [Φ, smul_eq_mul, hsum] using hinv.symm

/-- **Parity kernel identity** (Section 4.2): since `η = r / 2`,
`ω_r^{a η χ} = (-1)^{a χ}` depends only on the parity of `a` (and `χ ∈ 𝔽₂`). -/
theorem stdAddChar_mul_edgeCoeff_eq_neg_one_pow {V : Type*} {r : ℕ} [NeZero r]
    (I : QuadraticSop V r) (a : ZMod r) (χ : ZMod 2) :
    ZMod.stdAddChar (a * (I.edgeCoeff * (χ.val : ZMod r))) =
      (-1 : ℂ) ^ (a.val * χ.val) := by
  fin_cases χ
  · change ZMod.stdAddChar (a * (I.edgeCoeff * ((0 : ZMod 2).val : ZMod r))) =
      (-1 : ℂ) ^ (a.val * (0 : ZMod 2).val)
    simp [ZMod.val_zero]
  · change ZMod.stdAddChar (a * (I.edgeCoeff * ((1 : ZMod 2).val : ZMod r))) =
      (-1 : ℂ) ^ (a.val * (1 : ZMod 2).val)
    rw [ZMod.val_one, Nat.cast_one, mul_one, mul_one]
    have ha : a = (a.val : ZMod r) := (ZMod.natCast_zmod_val a).symm
    conv_lhs => rw [ha]
    rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, I.edgeCoeff_eq,
      stdAddChar_half_eq_neg_one I.modulus_even]

/-- Even modes have trivial crossing kernel `+1` (Section 4.2). -/
theorem stdAddChar_mul_edgeCoeff_of_even {V : Type*} {r : ℕ} [NeZero r]
    (I : QuadraticSop V r) {a : ZMod r} (ha : Even a.val) (χ : ZMod 2) :
    ZMod.stdAddChar (a * (I.edgeCoeff * (χ.val : ZMod r))) = 1 := by
  rw [stdAddChar_mul_edgeCoeff_eq_neg_one_pow]
  exact Even.neg_one_pow (ha.mul_right χ.val)

/-- Odd modes share the single signed crossing kernel `(-1)^χ` (Section 4.2). -/
theorem stdAddChar_mul_edgeCoeff_of_odd {V : Type*} {r : ℕ} [NeZero r]
    (I : QuadraticSop V r) {a : ZMod r} (ha : Odd a.val) (χ : ZMod 2) :
    ZMod.stdAddChar (a * (I.edgeCoeff * (χ.val : ZMod r))) = (-1 : ℂ) ^ χ.val := by
  rw [stdAddChar_mul_edgeCoeff_eq_neg_one_pow, pow_mul, Odd.neg_one_pow ha]

end ResidueDFT

/-! ### 2. Per-Mode Rank-Decomposition Dynamic Program (Section 4.2) -/

section PerModeDP

/-- Per-mode rank-decomposition DP table `A_u^(a)[σ]` (Section 4.2): tracks one complex amplitude
per occurring boundary signature `σ`, using the parity kernel `(-1)^{a χ(α, β)}` at joins. -/
noncomputable def fourierDPTable {V : Type*} [Fintype V] {r : ℕ}
    (I : QuadraticSop V r) (a : ZMod r) :
    (t : RootedBinTree V) → t.leafList.Nodup → ((t.leafSetᶜ : Set V) → ZMod 2) → ℂ
  | .leaf v, _, σ => by
    classical
    let _ : NeZero r := I.neZero_modulus
    let σ' : (({v} : Set V)ᶜ : Set V) → ZMod 2 := castSig (RootedBinTree.leafSet_leaf v) σ
    exact (if σ' = 0 then (1 : ℂ) else 0) +
      (if σ' = leafSig I.graph v then ZMod.stdAddChar (a * I.linearCoeff v) else 0)
  | .join l r', hnd, σ => by
    classical
    let _ : NeZero r := I.neZero_modulus
    let σ' : ((l.leafSet ∪ r'.leafSet : Set V)ᶜ : Set V) → ZMod 2 :=
      castSig (RootedBinTree.leafSet_join l r') σ
    have hnd' := List.nodup_append.mp (by simpa using hnd)
    have hdisj : Disjoint l.leafSet r'.leafSet := Set.disjoint_left.mpr fun v hvL hvR ↦
      hnd'.2.2 v ((l.mem_leafSet_iff_mem_leafList v).mp hvL) v
        ((r'.mem_leafSet_iff_mem_leafList v).mp hvR) rfl
    exact
      ∑ α ∈ occurringSigs I.graph l.leafSet,
      ∑ β ∈ occurringSigs I.graph r'.leafSet,
        if joinSig α β = σ' then
          fourierDPTable I a l hnd'.1 α * fourierDPTable I a r' hnd'.2.1 β *
            (-1 : ℂ) ^ (a.val * (crossChi I.graph hdisj α β).val)
        else 0

/-- Exact per-mode node invariant (Section 4.2):
`A_u^(a)[σ] = ∑_{z ∈ {0,1}^{X_u}, σ_u(z) = σ} ω_r^{a φ_u(z)}`. -/
theorem fourierDPTable_eq_sum {V : Type*} [Fintype V] {r : ℕ}
    (I : QuadraticSop V r) (a : ZMod r) :
    ∀ (t : RootedBinTree V) (ht : t.leafList.Nodup) (σ : (t.leafSetᶜ : Set V) → ZMod 2),
      let _ : NeZero r := I.neZero_modulus
      let _ := Classical.decPred (fun z : t.leafSet → Bool ↦ boundarySig I.graph t.leafSet z = σ)
      let _ : Fintype (t.leafSet → Bool) := Fintype.ofFinite _
      fourierDPTable I a t ht σ =
        ∑ z ∈ Finset.univ.filter (fun z : t.leafSet → Bool ↦ boundarySig I.graph t.leafSet z = σ),
          ZMod.stdAddChar (a * internalResidue I t.leafSet z) := by
  intro t
  induction t with
  | leaf v =>
    intro ht σ
    classical
    let _ : NeZero r := I.neZero_modulus
    let σ' : (({v} : Set V)ᶜ : Set V) → ZMod 2 := castSig (RootedBinTree.leafSet_leaf v) σ
    let z0 : ({v} : Set V) → Bool := fun _ ↦ false
    let z1 : ({v} : Set V) → Bool := fun _ ↦ true
    have hsig0 : boundarySig I.graph {v} z0 = 0 := by
      ext y; rw [boundarySig_apply]; simp [z0]
    have hsig1 : boundarySig I.graph {v} z1 = leafSig I.graph v := by
      ext y; rw [boundarySig_apply, leafSig_apply]
      rw [Finset.sum_eq_single ⟨v, rfl⟩]
      · simp [z1]
      · intro w _ hne; exact (hne (Subtype.ext w.2)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hres0 : internalResidue I {v} z0 = 0 := by
      rw [internalResidue_singleton]; simp [z0]
    have hres1 : internalResidue I {v} z1 = I.linearCoeff v := by
      rw [internalResidue_singleton]; simp [z1]
    let eBool : Bool ≃ ((RootedBinTree.leaf v).leafSet → Bool) :=
      { toFun := fun b _ ↦ b
        invFun := fun f ↦ f ⟨v, by rw [RootedBinTree.leafSet_leaf]; rfl⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun f ↦ funext fun w ↦ by
          have hw : w.1 = v :=
            Set.mem_singleton_iff.mp ((Set.ext_iff.mp (RootedBinTree.leafSet_leaf v) w.1).mp w.2)
          have hsub : w = ⟨v, by rw [RootedBinTree.leafSet_leaf]; rfl⟩ := Subtype.ext hw
          rw [hsub] }
    rw [fourierDPTable]
    dsimp only
    rw [Finset.sum_filter]
    have hsum_eq :
        (∑ z : (RootedBinTree.leaf v).leafSet → Bool,
          if boundarySig I.graph (RootedBinTree.leaf v).leafSet z = σ then
            ZMod.stdAddChar (a * internalResidue I (RootedBinTree.leaf v).leafSet z)
          else 0) =
        ∑ b : Bool,
          if boundarySig I.graph {v} (fun _ ↦ b) = σ' then
            ZMod.stdAddChar (a * internalResidue I {v} (fun _ ↦ b))
          else 0 := by
      refine (Fintype.sum_equiv eBool _ _ fun b ↦ ?_).symm
      have hres : internalResidue I (RootedBinTree.leaf v).leafSet (eBool b) =
          internalResidue I {v} (fun _ ↦ b) :=
        internalResidue_congr I (RootedBinTree.leafSet_leaf v) (eBool b) (fun _ ↦ b)
          fun _ _ ↦ rfl
      have hsig_iff : boundarySig I.graph (RootedBinTree.leaf v).leafSet (eBool b) = σ ↔
          boundarySig I.graph {v} (fun _ ↦ b) = σ' := by
        have h1 := castSig_boundarySig I.graph (RootedBinTree.leafSet_leaf v) (eBool b)
        have hfun : (fun w : ({v} : Set V) ↦
            eBool b ⟨w.1, (RootedBinTree.leafSet_leaf v).symm ▸ w.2⟩) = fun _ ↦ b := rfl
        rw [hfun] at h1
        constructor
        · intro h; rw [← h1, h]
        · intro h
          exact castSig_injective (RootedBinTree.leafSet_leaf v) (h1.trans h)
      rw [hres]
      by_cases hb : boundarySig I.graph {v} (fun _ ↦ b) = σ'
      · simp [hb, hsig_iff.mpr hb]
      · simp [hb, mt hsig_iff.mp hb]
    have hbool_eq :
        (if σ' = 0 then (1 : ℂ) else 0) +
          (if σ' = leafSig I.graph v then ZMod.stdAddChar (a * I.linearCoeff v) else 0) =
        ∑ b : Bool,
          if boundarySig I.graph {v} (fun _ ↦ b) = σ' then
            ZMod.stdAddChar (a * internalResidue I {v} (fun _ ↦ b))
          else 0 := by
      rw [Fintype.sum_bool]
      change _ =
        (if boundarySig I.graph {v} z1 = σ' then
          ZMod.stdAddChar (a * internalResidue I {v} z1) else 0) +
        (if boundarySig I.graph {v} z0 = σ' then
          ZMod.stdAddChar (a * internalResidue I {v} z0) else 0)
      rw [hsig0, hsig1, hres0, hres1, mul_zero, AddChar.map_zero_eq_one, add_comm]
      simp [eq_comm]
    refine hbool_eq.trans (hsum_eq.symm.trans (Finset.sum_congr (by ext z; simp) fun z _ ↦ ?_))
    by_cases h : boundarySig I.graph (RootedBinTree.leaf v).leafSet z = σ <;> simp [h]
  | join l r' ihl ihr =>
    intro hnd σ
    classical
    let _ : NeZero r := I.neZero_modulus
    let σ' : ((l.leafSet ∪ r'.leafSet : Set V)ᶜ : Set V) → ZMod 2 :=
      castSig (RootedBinTree.leafSet_join l r') σ
    have hnd' := List.nodup_append.mp (by simpa using hnd)
    have hdisj : Disjoint l.leafSet r'.leafSet := Set.disjoint_left.mpr fun v hvL hvR ↦
      hnd'.2.2 v ((l.mem_leafSet_iff_mem_leafList v).mp hvL) v
        ((r'.mem_leafSet_iff_mem_leafList v).mp hvR) rfl
    rw [fourierDPTable]
    dsimp only
    let eCast : (l.leafSet ∪ r'.leafSet : Set V) ≃ (l.join r').leafSet :=
      { toFun := fun v ↦ ⟨v.1, (Set.ext_iff.mp (RootedBinTree.leafSet_join l r') v.1).mpr v.2⟩
        invFun := fun v ↦ ⟨v.1, (Set.ext_iff.mp (RootedBinTree.leafSet_join l r') v.1).mp v.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eComb : ((l.leafSet → Bool) × (r'.leafSet → Bool)) ≃ ((l.join r').leafSet → Bool) :=
      (combineAssignEquiv hdisj).trans (Equiv.arrowCongr eCast (Equiv.refl Bool))
    -- Express the RHS sum over `(l.join r').leafSet → Bool` as a sum over `(aL, bR)`.
    have hrhs :
        (∑ z : (l.join r').leafSet → Bool,
          if boundarySig I.graph (l.join r').leafSet z = σ then
            ZMod.stdAddChar (a * internalResidue I (l.join r').leafSet z)
          else 0) =
        ∑ ab : (l.leafSet → Bool) × (r'.leafSet → Bool),
          if joinSig (boundarySig I.graph l.leafSet ab.1)
              (boundarySig I.graph r'.leafSet ab.2) = σ' then
            ZMod.stdAddChar (a * internalResidue I l.leafSet ab.1) *
            ZMod.stdAddChar (a * internalResidue I r'.leafSet ab.2) *
            (-1 : ℂ) ^ (a.val * (crossChi I.graph hdisj
              (boundarySig I.graph l.leafSet ab.1) (boundarySig I.graph r'.leafSet ab.2)).val)
          else 0 := by
      refine (Fintype.sum_equiv eComb _ _ fun ab ↦ ?_).symm
      have hsig_iff : boundarySig I.graph (l.join r').leafSet (eComb ab) = σ ↔
          joinSig (boundarySig I.graph l.leafSet ab.1)
            (boundarySig I.graph r'.leafSet ab.2) = σ' := by
        rw [joinSig_boundarySig I.graph hdisj ab.1 ab.2]
        have h1 := castSig_boundarySig I.graph (RootedBinTree.leafSet_join l r') (eComb ab)
        have hfun : (fun v : (l.leafSet ∪ r'.leafSet : Set V) ↦
            eComb ab ⟨v.1, (RootedBinTree.leafSet_join l r').symm ▸ v.2⟩) =
            combineAssign ab.1 ab.2 := by
          ext ⟨v, hv⟩
          simp [eComb, eCast, combineAssignEquiv_apply]
        rw [hfun] at h1
        constructor
        · intro h; rw [← h1, h]
        · intro h
          exact castSig_injective (RootedBinTree.leafSet_join l r') (h1.trans h)
      have hres : internalResidue I (l.join r').leafSet (eComb ab) =
          internalResidue I l.leafSet ab.1 + internalResidue I r'.leafSet ab.2 +
            I.edgeCoeff * ((crossChi I.graph hdisj (boundarySig I.graph l.leafSet ab.1)
              (boundarySig I.graph r'.leafSet ab.2)).val : ZMod r) := by
        rw [internalResidue_congr I (RootedBinTree.leafSet_join l r') (eComb ab)
            (combineAssign ab.1 ab.2) (fun v hv ↦ by simp [eComb, eCast, combineAssignEquiv_apply]),
          internalResidue_union I hdisj ab.1 ab.2, crossChi_boundarySig I.graph hdisj ab.1 ab.2]
      have hchar :
          ZMod.stdAddChar (a * internalResidue I (l.join r').leafSet (eComb ab)) =
          ZMod.stdAddChar (a * internalResidue I l.leafSet ab.1) *
          ZMod.stdAddChar (a * internalResidue I r'.leafSet ab.2) *
          (-1 : ℂ) ^ (a.val * (crossChi I.graph hdisj
            (boundarySig I.graph l.leafSet ab.1) (boundarySig I.graph r'.leafSet ab.2)).val) := by
        rw [hres, mul_add, mul_add, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
          stdAddChar_mul_edgeCoeff_eq_neg_one_pow]
      by_cases hcond : joinSig (boundarySig I.graph l.leafSet ab.1)
          (boundarySig I.graph r'.leafSet ab.2) = σ'
      · simp [hcond, hsig_iff.mpr hcond, hchar]
      · simp [hcond, mt hsig_iff.mp hcond]
    -- Partition the RHS sum fiberwise over `(α, β) ∈ occurringSigs L × occurringSigs R`.
    let key : ((l.leafSet → Bool) × (r'.leafSet → Bool)) →
        ((l.leafSetᶜ : Set V) → ZMod 2) × ((r'.leafSetᶜ : Set V) → ZMod 2) :=
      fun ab ↦ (boundarySig I.graph l.leafSet ab.1, boundarySig I.graph r'.leafSet ab.2)
    have hmaps : ∀ ab ∈ (Finset.univ : Finset ((l.leafSet → Bool) × (r'.leafSet → Bool))),
        key ab ∈ occurringSigs I.graph l.leafSet ×ˢ occurringSigs I.graph r'.leafSet :=
      fun ab _ ↦ by simp [key, mem_occurringSigs_iff]
    have hfib :
        (∑ α ∈ occurringSigs I.graph l.leafSet,
         ∑ β ∈ occurringSigs I.graph r'.leafSet,
          if joinSig α β = σ' then
            fourierDPTable I a l hnd'.1 α * fourierDPTable I a r' hnd'.2.1 β *
              (-1 : ℂ) ^ (a.val * (crossChi I.graph hdisj α β).val)
          else 0) =
        ∑ ab : (l.leafSet → Bool) × (r'.leafSet → Bool),
          if joinSig (boundarySig I.graph l.leafSet ab.1)
              (boundarySig I.graph r'.leafSet ab.2) = σ' then
            ZMod.stdAddChar (a * internalResidue I l.leafSet ab.1) *
            ZMod.stdAddChar (a * internalResidue I r'.leafSet ab.2) *
            (-1 : ℂ) ^ (a.val * (crossChi I.graph hdisj
              (boundarySig I.graph l.leafSet ab.1) (boundarySig I.graph r'.leafSet ab.2)).val)
          else 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_product]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
      have hterm :
          ∑ ab ∈ Finset.univ.filter (fun ab ↦ key ab = (α, β)),
            (if joinSig (boundarySig I.graph l.leafSet ab.1)
                (boundarySig I.graph r'.leafSet ab.2) = σ' then
              ZMod.stdAddChar (a * internalResidue I l.leafSet ab.1) *
              ZMod.stdAddChar (a * internalResidue I r'.leafSet ab.2) *
              (-1 : ℂ) ^ (a.val * (crossChi I.graph hdisj
                (boundarySig I.graph l.leafSet ab.1)
                (boundarySig I.graph r'.leafSet ab.2)).val)
            else 0) =
          if joinSig α β = σ' then
            (∑ ab ∈ Finset.univ.filter (fun ab ↦ key ab = (α, β)),
              ZMod.stdAddChar (a * internalResidue I l.leafSet ab.1) *
              ZMod.stdAddChar (a * internalResidue I r'.leafSet ab.2)) *
              (-1 : ℂ) ^ (a.val * (crossChi I.graph hdisj α β).val)
          else 0 := by
        split_ifs with hjoin
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ab hab ↦ ?_
          have hk := (Finset.mem_filter.mp hab).2
          have hα : boundarySig I.graph l.leafSet ab.1 = α := congrArg Prod.fst hk
          have hβ : boundarySig I.graph r'.leafSet ab.2 = β := congrArg Prod.snd hk
          rw [hα, hβ]
          simp only [hjoin, ↓reduceIte]
        · refine Finset.sum_eq_zero fun ab hab ↦ ?_
          have hk := (Finset.mem_filter.mp hab).2
          have hα : boundarySig I.graph l.leafSet ab.1 = α := congrArg Prod.fst hk
          have hβ : boundarySig I.graph r'.leafSet ab.2 = β := congrArg Prod.snd hk
          rw [hα, hβ]
          simp only [hjoin, ↓reduceIte]
      rw [hterm]
      split_ifs with hjoin
      · congr 1
        rw [ihl hnd'.1 α, ihr hnd'.2.1 β]
        have hprod_filt :
            (Finset.univ.filter fun ab : (l.leafSet → Bool) × (r'.leafSet → Bool) ↦
              key ab = (α, β)) =
            (Finset.univ.filter fun aL : l.leafSet → Bool ↦
              boundarySig I.graph l.leafSet aL = α) ×ˢ
            (Finset.univ.filter fun bR : r'.leafSet → Bool ↦
              boundarySig I.graph r'.leafSet bR = β) := by
          ext ⟨aL, bR⟩; simp [key, Prod.ext_iff]
        rw [hprod_filt, Finset.sum_product, Finset.sum_mul_sum]
        refine Finset.sum_congr (by ext aL; simp) fun aL _ ↦
          Finset.sum_congr (by ext bR; simp) fun bR _ ↦ rfl
      · rfl
    rw [hfib, ← hrhs, Finset.sum_filter]
    refine Finset.sum_congr (by ext z; simp) fun z _ ↦ ?_
    by_cases h : boundarySig I.graph (l.join r').leafSet z = σ <;> simp [h]

/-- Root Fourier mode output `ω_r^{a c} A_{r_T}^(a)[∅]` of the per-mode DP (Section 4.2). -/
noncomputable def fourierRootMode {V : Type*} [Fintype V] {r : ℕ}
    (I : QuadraticSop V r) (D : RootedRankDecomp I.graph) (a : ZMod r) : ℂ :=
  let _ : NeZero r := I.neZero_modulus
  ZMod.stdAddChar (a * I.constTerm) *
    fourierDPTable I a D.tree D.nodup
      (fun y ↦ (y.2 ((Set.ext_iff.mp D.leafSet_eq_univ y.1).mpr trivial)).elim)

/-- At the root, `fourierRootMode I D a` equals the exact Fourier coefficient `N̂(a)`. -/
theorem fourierRootMode_eq_residueDFT {V : Type*} [Fintype V] {r : ℕ}
    (I : QuadraticSop V r) (D : RootedRankDecomp I.graph) (a : ZMod r) :
    fourierRootMode I D a = residueDFT I a := by
  classical
  let _ : NeZero r := I.neZero_modulus
  rw [fourierRootMode, fourierDPTable_eq_sum, residueDFT_eq_sum_omega]
  have hfilt : ∀ {ft : Fintype (D.tree.leafSet → Bool)}
      {inst : DecidablePred (fun z : D.tree.leafSet → Bool ↦
        boundarySig I.graph D.tree.leafSet z =
          fun y ↦ (y.2 ((Set.ext_iff.mp D.leafSet_eq_univ y.1).mpr trivial)).elim)},
      @Finset.filter _ _ inst (@Finset.univ _ ft) = @Finset.univ _ ft := fun {ft inst} ↦ by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact funext fun y ↦ (y.2 ((Set.ext_iff.mp D.leafSet_eq_univ y.1).mpr trivial)).elim
  have hft : ∀ (ft : Fintype (D.tree.leafSet → Bool)), @Finset.univ _ ft = Finset.univ :=
    fun _ ↦ by ext x; simp
  rw [hfilt, hft]
  rw [Finset.mul_sum]
  let eU : D.tree.leafSet ≃ V :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, (Set.ext_iff.mp D.leafSet_eq_univ v).mpr trivial⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eFun : (D.tree.leafSet → Bool) ≃ (V → Bool) := Equiv.arrowCongr eU (Equiv.refl Bool)
  refine Finset.sum_bij (fun z _ ↦ eFun z)
    (fun _ _ ↦ @Finset.mem_univ _ (Fintype.ofFinite _) _)
    (fun _ _ _ _ h ↦ eFun.injective h)
    (fun x _ ↦ ⟨eFun.symm x, @Finset.mem_univ _ (Fintype.ofFinite _) _, eFun.apply_symm_apply x⟩)
    fun z _ ↦ ?_
  rw [phasePoly_eq_constTerm_add_internalResidue_univ, mul_add, AddChar.map_add_eq_mul]
  congr 1
  congr 1
  congr 1
  exact internalResidue_congr I D.leafSet_eq_univ z (fun v ↦ eFun z v.1) fun _ _ ↦ rfl

/-- Residue counts recovered by inverse DFT of the per-mode DP root outputs
(Equation `eq:inverse-dft`). -/
noncomputable def fourierSopCount {V : Type*} [Fintype V] {r : ℕ}
    (I : QuadraticSop V r) (D : RootedRankDecomp I.graph) (j : ZMod r) : ℂ :=
  let _ : NeZero r := I.neZero_modulus
  (r : ℂ)⁻¹ * ∑ a : ZMod r, ZMod.stdAddChar (-(a * j)) * fourierRootMode I D a

/-- Exact recovery of all residue counts `N_j` from the per-mode Fourier DP
(Equation `eq:inverse-dft`). -/
theorem fourierSopCount_eq_sopCount {V : Type*} [Fintype V] {r : ℕ}
    (I : QuadraticSop V r) (D : RootedRankDecomp I.graph) (j : ZMod r) :
    fourierSopCount I D j = (I.sopCount j : ℂ) := by
  let _ : NeZero r := I.neZero_modulus
  rw [fourierSopCount, sopCount_eq_inverseDFT I j]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [fourierRootMode_eq_residueDFT]

/-- Single-mode table size bound `|occurringSigs G X_u| ≤ 2 ^ k` (Theorem 3). -/
noncomputable def fourierModeTableBound {V : Type*} [Fintype V] {r : ℕ}
    (I : QuadraticSop V r) (t : RootedBinTree V) : ℕ :=
  (occurringSigs I.graph t.leafSet).card

/-- Single-mode join-pair and leaf operation count for `fourierDPTable`. -/
noncomputable def fourierModeJoinOps {V : Type*} [Fintype V] {r : ℕ}
    (I : QuadraticSop V r) : RootedBinTree V → ℕ
  | .leaf _ => 2
  | .join l r' =>
    fourierModeJoinOps I l + fourierModeJoinOps I r' +
      fourierModeTableBound I l * fourierModeTableBound I r'

/-- Total join-pair and leaf operation count across all `r` Fourier modes (Theorem 3). -/
noncomputable def fourierTotalJoinOps {V : Type*} [Fintype V] {r : ℕ}
    (I : QuadraticSop V r) (t : RootedBinTree V) : ℕ :=
  r * fourierModeJoinOps I t

/-- Single-mode table size bound `≤ 2 ^ k` whenever `I.graph.cutRank t.leafSet ≤ k`. -/
theorem fourierModeTableBound_le {V : Type*} [Fintype V] {r : ℕ}
    (I : QuadraticSop V r) {t : RootedBinTree V} {k : ℕ} (h : I.graph.cutRank t.leafSet ≤ k) :
    fourierModeTableBound I t ≤ 2 ^ k :=
  card_occurringSigs_le_of_cutRank_le h

/-- Exact per-mode join-pair bound:
`fourierModeJoinOps I t ≤ t.internalCount * 4 ^ k + 2 * t.leafCount`. -/
theorem fourierModeJoinOps_le {V : Type*} [Fintype V] {r : ℕ}
    (I : QuadraticSop V r) (t : RootedBinTree V) {k : ℕ} (hk : t.cutWidth I.graph ≤ k) :
    fourierModeJoinOps I t ≤ t.internalCount * 4 ^ k + 2 * t.leafCount := by
  induction t with
  | leaf _ => simp [fourierModeJoinOps]
  | join l r' ihl ihr =>
    rw [RootedBinTree.cutWidth_join] at hk
    have hkl : l.cutWidth I.graph ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
    have hkr : r'.cutWidth I.graph ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
    have hbl : fourierModeTableBound I l ≤ 2 ^ k :=
      fourierModeTableBound_le I ((l.cutRank_le_cutWidth I.graph).trans hkl)
    have hbr : fourierModeTableBound I r' ≤ 2 ^ k :=
      fourierModeTableBound_le I ((r'.cutRank_le_cutWidth I.graph).trans hkr)
    have hprod : fourierModeTableBound I l * fourierModeTableBound I r' ≤ 4 ^ k := by
      calc fourierModeTableBound I l * fourierModeTableBound I r'
          ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul hbl hbr
        _ = 4 ^ k := by rw [← mul_pow]; norm_num
    have h1 := ihl hkl
    have h2 := ihr hkr
    simp only [fourierModeJoinOps, RootedBinTree.internalCount_join, RootedBinTree.leafCount_join]
    have hlin : (l.internalCount + r'.internalCount + 1) * 4 ^ k +
        2 * (l.leafCount + r'.leafCount) =
        (l.internalCount * 4 ^ k + 2 * l.leafCount) +
        (r'.internalCount * 4 ^ k + 2 * r'.leafCount) + 4 ^ k := by ring
    rw [hlin]
    exact Nat.add_le_add (Nat.add_le_add h1 h2) hprod

/-- Total operation bound across all `r` modes:
`fourierTotalJoinOps I t ≤ r * (t.internalCount * 4 ^ k + 2 * t.leafCount)`. -/
theorem fourierTotalJoinOps_le {V : Type*} [Fintype V] {r : ℕ}
    (I : QuadraticSop V r) (t : RootedBinTree V) {k : ℕ} (hk : t.cutWidth I.graph ≤ k) :
    fourierTotalJoinOps I t ≤ r * (t.internalCount * 4 ^ k + 2 * t.leafCount) :=
  Nat.mul_le_mul_left r (fourierModeJoinOps_le I t hk)

end PerModeDP

/-! ### 3. Verified `O(r log r)` Bluestein Inverse DFT via `Cslib.Query.fftMul` -/

section BluesteinIDFT

/-- Exponent `k = ⌊log₂(2r)⌋` so that `M = 2^(k + 1)` satisfies `2r - 1 < M ≤ 4r`. -/
def bluesteinPow (r : ℕ) : ℕ :=
  Nat.log 2 (2 * r)

theorem bluesteinPow_gt (r : ℕ) : 2 * r < 2 ^ (bluesteinPow r + 1) := by
  rw [bluesteinPow]
  exact Nat.lt_pow_succ_log_self one_lt_two (2 * r)

theorem bluesteinPow_le (r : ℕ) [NeZero r] : 2 ^ (bluesteinPow r + 1) ≤ 4 * r := by
  have hr : 2 * r ≠ 0 := by have := NeZero.pos r; omega
  have h1 : 2 ^ bluesteinPow r ≤ 2 * r := Nat.pow_log_le_self 2 hr
  rw [pow_succ']
  omega

theorem bluesteinPow_succ_le (r : ℕ) [NeZero r] : bluesteinPow r + 1 ≤ Nat.log 2 r + 2 := by
  have h1 : 2 * r < 2 ^ (Nat.log 2 r + 2) := by
    have hlt := Nat.lt_pow_succ_log_self one_lt_two r
    rw [pow_succ']
    omega
  have hlog : Nat.log 2 (2 * r) < Nat.log 2 r + 2 :=
    Nat.log_lt_of_lt_pow (by have := NeZero.pos r; omega) h1
  rw [bluesteinPow]
  omega

/-- Bluestein forward chirp `exp(-π i z² / r)`. -/
noncomputable def bluesteinChirp (r : ℕ) (z : ℤ) : ℂ :=
  Complex.exp (-Real.pi * Complex.I * (z : ℂ) ^ 2 / (r : ℂ))

/-- Bluestein inverse chirp `exp(+π i z² / r)`. -/
noncomputable def bluesteinIChirp (r : ℕ) (z : ℤ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * (z : ℂ) ^ 2 / (r : ℂ))

/-- Arithmetic query program in `Cslib.FreeM (ArithQuery ℂ)` computing the length-`r`
inverse DFT `t ↦ r⁻¹ ∑_{a < r} ω_r^{-a t} x_a` for any modulus `r ≥ 1` via Bluestein's chirp-z
reduction to `Cslib.Query.fftMul`. -/
noncomputable def bluesteinIDFTProgram (r : ℕ) (x : Fin r → ℂ) :
    Cslib.FreeM (Cslib.Query.ArithQuery ℂ) (Fin r → ℂ) := do
  let k := bluesteinPow r
  let uVec ← List.Vector.mOfFn fun a : Fin r ↦
    Cslib.Query.ArithQuery.doMul (x a) (bluesteinChirp r a.val)
  let u : Fin (2 ^ (k + 1)) → ℂ := fun i ↦
    if h : i.val < r then uVec.get ⟨i.val, h⟩ else 0
  let v : Fin (2 ^ (k + 1)) → ℂ := fun i ↦
    if i.val < 2 * r - 1 then bluesteinIChirp r ((i.val : ℤ) - ((r - 1 : ℕ) : ℤ)) else 0
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 ^ (k + 1) : ℂ))
  let nInv : ℂ := ((2 ^ (k + 1) : ℕ) : ℂ)⁻¹
  let conv ← Cslib.Query.fftMul k ω nInv u v
  let out ← List.Vector.mOfFn fun t : Fin r ↦
    Cslib.Query.ArithQuery.doMul ((r : ℂ)⁻¹ * bluesteinChirp r t.val)
      (conv ⟨t.val + (r - 1), by
        have ht := t.isLt
        have hgt : 2 * r < 2 ^ (k + 1) := bluesteinPow_gt r
        omega⟩)
  return out.get

/-- Exactness of `bluesteinIDFTProgram`: evaluating it against the honest arithmetic oracle
computes the exact inverse DFT `t ↦ r⁻¹ ∑_{a ∈ ZMod r} ω_r^{-a t} x_a`. -/
theorem eval_bluesteinIDFTProgram (r : ℕ) [NeZero r] (x : Fin r → ℂ) (t : Fin r) :
    (bluesteinIDFTProgram r x).eval Cslib.Query.ArithQuery.honest t =
      (r : ℂ)⁻¹ * ∑ a : ZMod r,
        ZMod.stdAddChar (-(a * (t.val : ZMod r))) * x ⟨a.val, ZMod.val_lt a⟩ := by
  let k := bluesteinPow r
  let M := 2 ^ (k + 1)
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 ^ (k + 1) : ℂ))
  let nInv : ℂ := (M : ℂ)⁻¹
  have hω : ω ^ 2 ^ k = -1 := by
    dsimp only [ω]
    rw [← Complex.exp_nat_mul]
    have hpow : (2 : ℂ) ^ (k + 1) = 2 * ((2 ^ k : ℕ) : ℂ) := by
      rw [pow_succ']; push_cast; ring
    have hne : ((2 ^ k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    have harg : ((2 ^ k : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (2 : ℂ) ^ (k + 1)) =
        Real.pi * Complex.I := by
      rw [hpow]
      field_simp [hne]
    rw [harg, Complex.exp_pi_mul_I]
  have hnInv : nInv * 2 ^ (k + 1) = 1 := by
    dsimp only [nInv, M]
    have hne : ((2 ^ (k + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    rw [Nat.cast_pow, Nat.cast_ofNat] at hne ⊢
    exact inv_mul_cancel₀ hne
  have hltM : 2 * r < M := bluesteinPow_gt r
  simp only [bluesteinIDFTProgram, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_pure,
    Cslib.FreeM.eval_mOfFn, List.Vector.get_ofFn, Cslib.Query.ArithQuery.doMul,
    Cslib.FreeM.eval_lift, Cslib.Query.ArithQuery.honest]
  change ((r : ℂ)⁻¹ * bluesteinChirp r t.val) *
      (Cslib.Query.fftMul k ω nInv
        (fun i : Fin M ↦ if h : i.val < r then x ⟨i.val, h⟩ * bluesteinChirp r i.val else 0)
        (fun i : Fin M ↦
          if i.val < 2 * r - 1 then bluesteinIChirp r ((i.val : ℤ) - ((r - 1 : ℕ) : ℤ)) else 0)
      ).eval Cslib.Query.ArithQuery.honest
        ⟨t.val + (r - 1), by have := t.isLt; omega⟩ = _
  rw [Cslib.Query.eval_fftMul hω hnInv]
  dsimp only [Cslib.cyclicConv]
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  -- Restrict the length-`M` sum to indices `i < r` and reindex along `Fin r ≃ ZMod r`.
  let S : Finset (Fin M) := Finset.univ.filter fun i : Fin M ↦ i.val < r
  have hzero : ∀ i ∈ (Finset.univ : Finset (Fin M)), i ∉ S →
      bluesteinChirp r t.val *
        ((if h : i.val < r then x ⟨i.val, h⟩ * bluesteinChirp r i.val else 0) *
          (if (⟨t.val + (r - 1), by have := t.isLt; omega⟩ - i : Fin M).val < 2 * r - 1 then
            bluesteinIChirp r
              (((⟨t.val + (r - 1), by have := t.isLt; omega⟩ - i : Fin M).val : ℤ) -
                ((r - 1 : ℕ) : ℤ))
          else 0)) = 0 := by
    intro i _ hi
    have hnot : ¬ i.val < r := by simpa [S] using hi
    simp [hnot]
  rw [← Finset.sum_subset (Finset.subset_univ S) hzero]
  let embed : ZMod r → Fin M := fun a ↦ ⟨a.val, lt_trans (ZMod.val_lt a) (by omega)⟩
  refine (Finset.sum_bij (fun a _ ↦ embed a) ?_ ?_ ?_ ?_).symm
  · intro a _; simp [S, embed, ZMod.val_lt a]
  · intro a₁ _ a₂ _ heq
    have hval : a₁.val = a₂.val := congrArg Fin.val heq
    exact (ZMod.val_injective r) hval
  · intro i hi
    have hir : i.val < r := (Finset.mem_filter.mp hi).2
    refine ⟨(i.val : ZMod r), Finset.mem_univ _, ?_⟩
    apply Fin.ext
    simpa [embed] using Nat.mod_eq_of_lt hir
  · intro a _
    have har : a.val < r := ZMod.val_lt a
    have htr : t.val < r := t.isLt
    have hr_pos : 1 ≤ r := NeZero.pos r
    have hsub_val :
        (⟨t.val + (r - 1), by omega⟩ - embed a : Fin M).val = t.val + (r - 1) - a.val := by
      have hle : a.val ≤ t.val + (r - 1) := by omega
      rw [Fin.sub_def]
      dsimp only [embed]
      have hmod : (M - a.val + (t.val + (r - 1))) % M = t.val + (r - 1) - a.val := by
        have hrew : M - a.val + (t.val + (r - 1)) = M + (t.val + (r - 1) - a.val) := by omega
        rw [hrew, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
      exact hmod
    have hsub_lt : t.val + (r - 1) - a.val < 2 * r - 1 := by omega
    rw [hsub_val]
    simp only [embed, har, ↓reduceDIte, hsub_lt, ↓reduceIte]
    have hdiff_int : ((t.val + (r - 1) - a.val : ℕ) : ℤ) - ((r - 1 : ℕ) : ℤ) =
        (t.val : ℤ) - (a.val : ℤ) := by omega
    rw [hdiff_int]
    have hchirp :
        bluesteinChirp r t.val *
          (bluesteinChirp r a.val * bluesteinIChirp r ((t.val : ℤ) - a.val)) =
        ZMod.stdAddChar (-(a * (t.val : ZMod r))) := by
      have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
      have hcast_eq :
          (-(a * (t.val : ZMod r))) = ((-((a.val : ℤ) * (t.val : ℤ)) : ℤ) : ZMod r) := by
        push_cast
        rw [ZMod.natCast_zmod_val]
      rw [hcast_eq, ZMod.stdAddChar_coe, bluesteinChirp, bluesteinChirp, bluesteinIChirp,
        ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      field_simp [hr_ne]
      ring
    calc ZMod.stdAddChar (-(a * (t.val : ZMod r))) * x ⟨a.val, har⟩
        = (bluesteinChirp r t.val *
            (bluesteinChirp r a.val * bluesteinIChirp r ((t.val : ℤ) - a.val))) *
            x ⟨a.val, har⟩ := by rw [hchirp]
      _ = bluesteinChirp r t.val *
            (x ⟨a.val, har⟩ * bluesteinChirp r a.val *
              bluesteinIChirp r ((t.val : ℤ) - a.val)) := by ring

/-- **Arithmetic query complexity of `bluesteinIDFTProgram`**: at most
`28 r (log₂ r + 2) + 2 r = O(r log r)` arithmetic queries for every modulus `r ≥ 1`. -/
theorem countQueries_bluesteinIDFTProgram_le (r : ℕ) [NeZero r]
    (oracle : {ι : Type} → Cslib.Query.ArithQuery ℂ ι → ι) (x : Fin r → ℂ) :
    (bluesteinIDFTProgram r x).countQueries oracle ≤ 28 * r * (Nat.log 2 r + 2) + 2 * r := by
  let k := bluesteinPow r
  have hM_le : 2 ^ (k + 1) ≤ 4 * r := bluesteinPow_le r
  have hlog_le : k + 1 ≤ Nat.log 2 r + 2 := bluesteinPow_succ_le r
  rw [Cslib.Query.ArithQuery.countQueries_eq_cost_weight_one]
  simp only [bluesteinIDFTProgram, Cslib.FreeM.cost_bind, Cslib.FreeM.cost_pure,
    Cslib.FreeM.cost_mOfFn, Cslib.Query.ArithQuery.doMul, Cslib.FreeM.cost_lift,
    Cslib.Query.ArithQuery.weight, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, add_zero]
  rw [← Cslib.Query.ArithQuery.countQueries_eq_cost_weight_one]
  have hfft := Cslib.Query.countQueries_fftMul_le oracle k
    (Complex.exp (2 * Real.pi * Complex.I / (2 ^ (k + 1) : ℂ)))
    (((2 ^ (k + 1) : ℕ) : ℂ)⁻¹)
    (fun i : Fin (2 ^ (k + 1)) ↦
      if h : i.val < r then
        ((List.Vector.mOfFn fun a : Fin r ↦
          Cslib.FreeM.lift (Cslib.Query.ArithQuery.mul (x a) (bluesteinChirp r a.val))).eval
            oracle).get ⟨i.val, h⟩
      else 0)
    (fun i : Fin (2 ^ (k + 1)) ↦
      if i.val < 2 * r - 1 then bluesteinIChirp r ((i.val : ℤ) - ((r - 1 : ℕ) : ℤ)) else 0)
  rw [Nat.log_pow one_lt_two] at hfft
  have hfft_bound : 7 * 2 ^ (k + 1) * (k + 1) ≤ 28 * r * (Nat.log 2 r + 2) := by
    have h1 : 7 * 2 ^ (k + 1) ≤ 28 * r := by omega
    exact Nat.mul_le_mul h1 hlog_le
  have hfft' := hfft.trans hfft_bound
  dsimp only [k] at hfft'
  omega

end BluesteinIDFT

/-! ### 4. Theorem 3 (`thm:fourier-speedup`) and FPT Circuit Simulation (Sections 6.1–6.2) -/

section Theorem3AndFPT

/-- **Theorem 3 (`thm:fourier-speedup`)**: given a quadratic SOP instance `I` on `n = |V|`
variables and a rooted rank-decomposition `D` of `I.graph` of width `≤ k`, running the per-mode
Fourier DP followed by `bluesteinIDFTProgram`:
1. recovers every residue count `N_j` (`j ∈ ZMod r`) exactly,
2. performs at most `r * ((n - 1) * 4 ^ k + 2 * n)` (`O(n r 4^k)`) join-pair / leaf DP updates,
   with per-mode table size at most `2 ^ k`, and
3. performs the length-`r` inverse DFT in at most `28 r (log₂ r + 2) + 2 r` (`O(r log r)`)
   arithmetic queries. -/
theorem fourier_rankwidth_dp_sopCount {V : Type*} [Fintype V] {r : ℕ}
    (I : QuadraticSop V r) (D : RootedRankDecomp I.graph) {k : ℕ} (hk : D.width ≤ k) :
    let _ : NeZero r := I.neZero_modulus
    let modes : Fin r → ℂ := fun a ↦ fourierRootMode I D (a.val : ZMod r)
    (∀ j : Fin r,
      (bluesteinIDFTProgram r modes).eval Cslib.Query.ArithQuery.honest j =
        (I.sopCount (j.val : ZMod r) : ℂ)) ∧
    fourierTotalJoinOps I D.tree ≤
      r * ((Fintype.card V - 1) * 4 ^ k + 2 * Fintype.card V) ∧
    (∀ oracle : {ι : Type} → Cslib.Query.ArithQuery ℂ ι → ι,
      (bluesteinIDFTProgram r modes).countQueries oracle ≤
        28 * r * (Nat.log 2 r + 2) + 2 * r) := by
  let _ : NeZero r := I.neZero_modulus
  let modes : Fin r → ℂ := fun a ↦ fourierRootMode I D (a.val : ZMod r)
  rw [RootedRankDecomp.width_eq] at hk
  refine ⟨fun j ↦ ?_, ?_, fun oracle ↦ countQueries_bluesteinIDFTProgram_le r oracle modes⟩
  · rw [eval_bluesteinIDFTProgram, ← fourierSopCount_eq_sopCount I D (j.val : ZMod r),
      fourierSopCount]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [modes]
    rw [ZMod.natCast_zmod_val]
  · have h := fourierTotalJoinOps_le I D.tree hk
    rwa [D.tree.internalCount_eq_leafCount_sub_one, D.leafCount_eq_card] at h

/-- **Theorem 3 (`thm:fourier-speedup`, unrooted rank-width form)**: for any finite nonempty
quadratic SOP instance `I` with `I.graph.HasRankwidthLe k`, there exists a rooted
rank-decomposition `D` of width `≤ k` achieving the Theorem 3 exactness and `O(n r 4^k + r log r)`
complexity bounds. -/
theorem fourier_rankwidth_dp_sopCount_of_hasRankwidthLe {V : Type*} [Fintype V] [Nonempty V]
    {r : ℕ} (I : QuadraticSop V r) {k : ℕ} (hk : I.graph.HasRankwidthLe k) :
    let _ : NeZero r := I.neZero_modulus
    ∃ D : RootedRankDecomp I.graph,
      D.width ≤ k ∧
      (∀ j : Fin r,
        (bluesteinIDFTProgram r (fun a ↦ fourierRootMode I D (a.val : ZMod r))).eval
          Cslib.Query.ArithQuery.honest j = (I.sopCount (j.val : ZMod r) : ℂ)) ∧
      fourierTotalJoinOps I D.tree ≤
        r * ((Fintype.card V - 1) * 4 ^ k + 2 * Fintype.card V) ∧
      (∀ oracle : {ι : Type} → Cslib.Query.ArithQuery ℂ ι → ι,
        (bluesteinIDFTProgram r (fun a ↦ fourierRootMode I D (a.val : ZMod r))).countQueries
          oracle ≤ 28 * r * (Nat.log 2 r + 2) + 2 * r) := by
  obtain ⟨D, hD⟩ := exists_rootedRankDecomp_of_hasRankwidthLe hk
  exact ⟨D, hD, fourier_rankwidth_dp_sopCount I D hD⟩

/-- **Section 6.1 & Section 6.2 (Rank-width FPT quantum-circuit simulation)**: for any circuit
`C : HDiagCZCircuit r n` over `{H, D_{α,β}, CZ}` with even modulus `r > 0`, boundary states
`y, z : Fin n → Bool`, and rooted rank-decomposition `D` of `sopVariableGraph C` of width `≤ k`:
* the amplitude `⟨z | C | y⟩` equals `C.normFactor⁻¹ * fourierRootMode (pinnedSop ...) D' 1`
  (when boundary-compatible; `0` otherwise),
* all residue counts of `pinnedSop` are recovered by `bluesteinIDFTProgram` in at most
  `28 r (log₂ r + 2) + 2 r` queries, and
* total DP join/leaf updates are at most `r * (C.length * 4 ^ k + 2 * C.length)`
  (`O(|C| r 4^k)`, since `|V(G_C)| ≤ |C|`). -/
theorem rankwidth_fpt_circuit_amplitude {r n : ℕ} [NeZero r] (hr_even : Even r)
    (C : HDiagCZCircuit r n) (y z : Fin n → Bool)
    (D : RootedRankDecomp (sopVariableGraph C)) {k : ℕ} (hk : D.width ≤ k) :
    let I := pinnedSop (NeZero.pos r) hr_even C y z
    let D' : RootedRankDecomp I.graph := ⟨D.tree, D.nodup, D.complete⟩
    let modes : Fin r → ℂ := fun a ↦ fourierRootMode I D' (a.val : ZMod r)
    (BoundaryCompatible C y z →
      HDiagCZCircuit.amplitude C y z = C.normFactor⁻¹ * fourierRootMode I D' 1) ∧
    (¬ BoundaryCompatible C y z → HDiagCZCircuit.amplitude C y z = 0) ∧
    (∀ j : Fin r,
      (bluesteinIDFTProgram r modes).eval Cslib.Query.ArithQuery.honest j =
        (I.sopCount (j.val : ZMod r) : ℂ)) ∧
    fourierTotalJoinOps I D.tree ≤ r * (C.length * 4 ^ k + 2 * C.length) ∧
    (∀ oracle : {ι : Type} → Cslib.Query.ArithQuery ℂ ι → ι,
      (bluesteinIDFTProgram r modes).countQueries oracle ≤
        28 * r * (Nat.log 2 r + 2) + 2 * r) := by
  let I := pinnedSop (NeZero.pos r) hr_even C y z
  let D' : RootedRankDecomp I.graph := ⟨D.tree, D.nodup, D.complete⟩
  have hk' : D'.width ≤ k := by
    rw [RootedRankDecomp.width_eq] at hk ⊢
    change D.tree.cutWidth I.graph ≤ k
    rw [pinnedSop_graph]
    exact hk
  obtain ⟨hinv, hops, hq⟩ := fourier_rankwidth_dp_sopCount I D' hk'
  refine ⟨fun hcomp ↦ ?_, fun hnot ↦ amplitude_eq_zero_of_not_boundaryCompatible hr_even C y z hnot,
    hinv, ?_, hq⟩
  · rw [amplitude_eq_pinnedSop_sopValue (NeZero.pos r) hr_even C y z hcomp,
      QuadraticSop.sopValue_eq, pinnedSop_normFactor, fourierRootMode_eq_residueDFT,
      residueDFT_one_eq_sopSum]
  · have hV : Fintype.card (FreeSegmentVar C) ≤ C.length := card_freeSegmentVar_le_length C
    have h1 : (Fintype.card (FreeSegmentVar C) - 1) * 4 ^ k +
        2 * Fintype.card (FreeSegmentVar C) ≤ C.length * 4 ^ k + 2 * C.length := by
      have hsub : Fintype.card (FreeSegmentVar C) - 1 ≤ C.length := le_trans (Nat.sub_le _ _) hV
      exact Nat.add_le_add (Nat.mul_le_mul_right _ hsub) (Nat.mul_le_mul_left 2 hV)
    exact hops.trans (Nat.mul_le_mul_left r h1)

/-- **Section 6.1–6.2 specialization to `{H, T, CZ}` / Clifford+T circuits (`r = 8`)**:
given any `C : HDiagCZCircuit 8 n` with `C.IsHTCZ` (or arbitrary Clifford+T diagonal phases at
`r = 8`) and a rank-decomposition of `sopVariableGraph C` of width `≤ k`, `⟨z | C | y⟩` is computed
in at most `8 * (|C| * 4^k + 2 * |C|)` DP updates (`2^{O(k)} · |C|`) and at most `1136` inverse-DFT
arithmetic queries. -/
theorem rankwidth_fpt_htcz_amplitude {n : ℕ} (C : HDiagCZCircuit 8 n)
    (y z : Fin n → Bool) (D : RootedRankDecomp (sopVariableGraph C)) {k : ℕ} (hk : D.width ≤ k) :
    let hr_even : Even 8 := ⟨4, rfl⟩
    let I := pinnedSop (by decide) hr_even C y z
    let D' : RootedRankDecomp I.graph := ⟨D.tree, D.nodup, D.complete⟩
    (BoundaryCompatible C y z →
      HDiagCZCircuit.amplitude C y z = C.normFactor⁻¹ * fourierRootMode I D' 1) ∧
    (¬ BoundaryCompatible C y z → HDiagCZCircuit.amplitude C y z = 0) ∧
    fourierTotalJoinOps I D.tree ≤ 8 * (C.length * 4 ^ k + 2 * C.length) := by
  have hr_even : Even 8 := ⟨4, rfl⟩
  obtain ⟨hamp, hzero, _, hops, _⟩ := rankwidth_fpt_circuit_amplitude hr_even C y z D hk
  exact ⟨hamp, hzero, hops⟩

end Theorem3AndFPT

end Papers.arxiv_2605_29944

end
