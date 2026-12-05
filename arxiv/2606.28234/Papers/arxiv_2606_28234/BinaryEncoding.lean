module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stuart Hadfield, Filip B. Maciejewski,
   Davide Venturelli, "Noise-Directed Adaptive Remapping for Integer Optimization: from qubits
   to (encoded) qudits", arXiv:2606.28234, https://arxiv.org/abs/2606.28234. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Binary
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2606_28234.BitflipAndNdar
public import Papers.arxiv_2606_28234.Defs

import Mathlib.Data.ZMod.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# NDAR for Binary and Gray Qubit Encodings (Section 4.1 & Remark 2)

Formalizes Section 4.1 (`sec:ndarencoded`, binary qubit encoding) and Remark 2 (Gray codes) of
`arXiv:2606.28234`:

- Binary encoding `ℰ : Fin (2^ℓ) ≃ (Fin ℓ → Bool)` reusing `Cslib.BitString.equivFin`, with
  `ℰ(0) = 0` (`|0…0⟩` feasible, all `2^ℓ` strings valid, zero extra hard constraints).
- Max-$k$-colorable subgraph binary cost Hamiltonian (Eq. (15) `eq:costHamBin`): exact equality
  with `costHamiltonian (maxKColorCost G)` via encoding, exact Pauli-`Z` expansion with `2^ℓ = k`
  terms per edge, verbatim `k = 4` (`ℓ = 2`) formula, and exact `2ℓ`-locality
  (`HasExactQubitLocality (2 * ℓ)`).
- Transverse-field mixer `∑_{v, j} X_{v, j}` (`HasExactQubitLocality 1`, factorizing into
  `ℓ n` single-qubit `X`-rotations) and uniform initial state `|+⟩^{⊗ ℓ n}`.
- SWAP counterexample (line 990): `SWAP₁₂† (Z₂ Z₃) SWAP₁₂ = Z₁ Z₃`, changing Pauli support.
- Reversible affine group `AGL(ℓ, 𝔽₂)` (lines 985–986): `SWAP` decomposes into 3 CNOT gates, and
  every affine bijection `x ↦ A x + b` (`det A ≠ 0` over `𝔽₂`) decomposes into `X` and `CNOT`
  gates via Mathlib's `Matrix.diagonal_transvection_induction_of_det_ne_zero`.
- Bitwise XOR gauge `V(y) = ⊗_{v, j} X_{v, j}^{y_{v, j}}` (Eq. (16) `eq:gaugeXfmBin`): size
  `(2^ℓ)^n = k^n`, aligns `|0…0⟩ ↦ |ℰ(y)⟩`, flips Pauli signs only (preserving Pauli support and
  `2ℓ`-locality), and leaves the transverse-field mixer and `|+⟩^{⊗ ℓ n}` invariant.
- Remark 2 (Gray codes): binary reflected Gray code `grayEncode ℓ : Fin (2^ℓ) ≃ (Fin ℓ → Bool)`
  with `grayEncode ℓ 0 = 0`, Hamming distance `1` between consecutive codewords, and full NDAR
  compatibility under bitflip gauges.

## Main definitions

- `Papers.arxiv_2606_28234.binaryEncode`, `binaryEncodeMulti`: binary encoding bijections.
- `Papers.arxiv_2606_28234.binaryEdgeEqProj`, `binaryMaxKColorHam`: Eq. (15) cost Hamiltonian.
- `Papers.arxiv_2606_28234.cnotPerm`, `swapBitsPerm`, `xAndCnotSubgroup`: reversible `X`/`CNOT`
  gate subgroup and affine transformations on `𝔽₂^ℓ`.
- `Papers.arxiv_2606_28234.binaryBitflipGauge`: Eq. (16) bitwise XOR gauge.
- `Papers.arxiv_2606_28234.grayCodeEquiv`, `grayEncode`, `grayEncodeMulti`,
  `grayBitflipGauge`: binary reflected Gray code and its bitflip gauge (Remark 2).

## Main results

- `Papers.arxiv_2606_28234.binaryMaxKColorHam_eq_costHamiltonian`,
  `Papers.arxiv_2606_28234.binaryEdgeEqProj_eq_pauliZ_sum`,
  `Papers.arxiv_2606_28234.binaryMaxKColorHam_k4_formula`,
  `Papers.arxiv_2606_28234.hasExactQubitLocality_binaryMaxKColorHam`.
- `Papers.arxiv_2606_28234.gaugeTransform_swap01_Z1Z2`,
  `Papers.arxiv_2606_28234.swapBitsPerm_eq_three_cnots`,
  `Papers.arxiv_2606_28234.affinePermZMod2_mem_xAndCnotSubgroup`.
- `Papers.arxiv_2606_28234.card_binaryBitflipGauge_range`,
  `Papers.arxiv_2606_28234.ketExpectation_gaugeTransform_binaryBitflipGauge`,
  `Papers.arxiv_2606_28234.grayEncode_adjacent_hammingDist`.
-/

public section

namespace Papers.arxiv_2606_28234

open Cslib.Quantum Cslib.BitString Matrix

/-! ### Binary Encoding Bijection and Cost Hamiltonian (Eq. (15)) -/

section BinaryCostHamiltonian

/-- Standard `ℓ`-qubit binary encoding `ℰ : Fin (2^ℓ) ≃ (Fin ℓ → Bool)` with bit `i` equal to
the `i`-th binary digit `(j : ℕ).testBit i` (Sec. 4.1, Eq. `eq:basis_states_bin`, lines 936–941).
Reuses `Cslib.BitString.equivFin`. -/
def binaryEncode (ℓ : ℕ) : Fin (2 ^ ℓ) ≃ (Fin ℓ → Bool) :=
  (Cslib.BitString.equivFin ℓ).symm

/-- `binaryEncode ℓ 0 = 0`, so the all-zeros attractor `|0…0⟩` is always a valid codeword
encoding color `0` (Sec. 4.1, line 977; Table 1). -/
@[simp]
theorem binaryEncode_zero (ℓ : ℕ) : binaryEncode ℓ 0 = 0 := by
  ext i
  simp [binaryEncode, Cslib.BitString.equivFin_symm_apply, Bool.zero_eq_false]

/-- Multi-vertex binary encoding `(V → Fin (2^ℓ)) ≃ (V × Fin ℓ → Bool)`. -/
def binaryEncodeMulti (V : Type*) (ℓ : ℕ) : (V → Fin (2 ^ ℓ)) ≃ (V × Fin ℓ → Bool) where
  toFun y p := binaryEncode ℓ (y p.1) p.2
  invFun x v := (binaryEncode ℓ).symm (fun i ↦ x (v, i))
  left_inv y := by ext v; simp
  right_inv x := by ext ⟨v, i⟩; simp

/-- `binaryEncodeMulti` maps the constant-`0` assignment to the all-zeros qubit string `0`. -/
@[simp]
theorem binaryEncodeMulti_zero (V : Type*) (ℓ : ℕ) : binaryEncodeMulti V ℓ 0 = 0 := by
  ext ⟨v, i⟩
  simp [binaryEncodeMulti]

/-- Every qubit string in `V × Fin ℓ → Bool` is a valid binary-encoded coloring (zero additional
hard constraints and valid-string probability `q = 1` when `k = 2^ℓ`; Table 1, Binary column). -/
theorem binaryEncodeMulti_bijective (V : Type*) (ℓ : ℕ) :
    Function.Bijective (binaryEncodeMulti V ℓ) :=
  (binaryEncodeMulti V ℓ).bijective

/-- Binary edge equality projector `∑_{j=0}^{2^ℓ - 1} |ℰ(j) ℰ(j)⟩⟨ℰ(j) ℰ(j)|` on vertices `u, v`
(Sec. 4.1, Eq. (15) `eq:costHamBin`, line 956). -/
noncomputable def binaryEdgeEqProj {V : Type*} [Fintype V] (ℓ : ℕ) (u v : V) :
    Matrix (V × Fin ℓ → Bool) (V × Fin ℓ → Bool) ℂ :=
  Matrix.diagonal fun x ↦ if (fun i : Fin ℓ ↦ x (u, i)) = (fun i : Fin ℓ ↦ x (v, i)) then 1 else 0

/-- Bitmask for the Pauli-`Z` string `∏_{i ∈ s} Z_{u, i} Z_{v, i}` on distinct vertices `u ≠ v`. -/
def binaryEdgeZMask {V : Type*} [DecidableEq V] (ℓ : ℕ) (u v : V) (s : Finset (Fin ℓ)) :
    V × Fin ℓ → Bool :=
  fun p ↦ decide ((p.1 = u ∨ p.1 = v) ∧ p.2 ∈ s)

private lemma signVal_dotProduct_eq_prod {ι : Type*} [Fintype ι] (b x : ι → Bool) :
    (signVal (b ⬝ᵥ x) : ℂ) = ∏ i : ι, if b i = true then (signVal (x i) : ℂ) else 1 := by
  have hsadd : ∀ u v : Bool, signVal (u + v) = signVal u * signVal v := by
    intro u v
    cases u <;> cases v <;>
      simp [Cslib.BitString.signVal, Bool.zero_eq_false]
  have hsum : ∀ s : Finset ι,
      (signVal (∑ i ∈ s, b i * x i) : ℂ) =
        ∏ i ∈ s, if b i = true then (signVal (x i) : ℂ) else 1 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [Bool.zero_eq_false, signVal_false]
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, hsadd, Complex.ofReal_mul, ih]
      congr 1
      cases b a <;> cases x a <;>
        simp [Cslib.BitString.signVal,
          show (false * false : Bool) = false by decide,
          show (false * true : Bool) = false by decide,
          show (true * false : Bool) = false by decide,
          show (true * true : Bool) = true by decide]
  simpa [dotProduct] using hsum Finset.univ

/-- Exact Pauli-`Z` expansion of `binaryEdgeEqProj` for distinct vertices `u ≠ v` (Sec. 4.1,
lines 956–963):
`∑_{j=0}^{2^ℓ-1} |ℰ(j)ℰ(j)⟩⟨ℰ(j)ℰ(j)| = 2^{-ℓ} ∑_{s ⊆ Fin ℓ} ∏_{i ∈ s} Z_{u,i} Z_{v,i}`. -/
theorem binaryEdgeEqProj_eq_pauliZ_sum {V : Type*} [Fintype V] [DecidableEq V] (ℓ : ℕ)
    {u v : V} (huv : u ≠ v) :
    binaryEdgeEqProj ℓ u v =
      ((2 : ℂ) ^ ℓ)⁻¹ • ∑ s : Finset (Fin ℓ), pauliZPow (binaryEdgeZMask ℓ u v s) := by
  ext x y
  rw [binaryEdgeEqProj, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    have hterm : ∀ s : Finset (Fin ℓ),
        pauliZPow (binaryEdgeZMask ℓ u v s) x x =
          ∏ i ∈ s, ((signVal (x (u, i)) : ℂ) * (signVal (x (v, i)) : ℂ)) := by
      intro s
      rw [pauliZPow_apply]
      simp only [↓reduceIte]
      rw [signVal_dotProduct_eq_prod]
      have hmask :
          (Finset.univ.filter fun p : V × Fin ℓ ↦ binaryEdgeZMask ℓ u v s p = true) =
            (s.image fun i ↦ (u, i)) ∪ (s.image fun i ↦ (v, i)) := by
        ext ⟨w, i⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, binaryEdgeZMask,
          decide_eq_true_eq, Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl | rfl, hi⟩
          · left; exact ⟨i, hi, rfl, rfl⟩
          · right; exact ⟨i, hi, rfl, rfl⟩
        · rintro (⟨j, hj, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩)
          · exact ⟨Or.inl rfl, hj⟩
          · exact ⟨Or.inr rfl, hj⟩
      have hdisj : Disjoint (s.image fun i : Fin ℓ ↦ (u, i)) (s.image fun i : Fin ℓ ↦ (v, i)) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨j, _, hEq⟩
        exact huv (Prod.mk.inj hEq).1.symm
      rw [← Finset.prod_filter, hmask, Finset.prod_union hdisj,
        Finset.prod_image (fun i _ j _ h ↦ (Prod.mk.inj h).2),
        Finset.prod_image (fun i _ j _ h ↦ (Prod.mk.inj h).2),
        ← Finset.prod_mul_distrib]
    rw [Finset.sum_congr rfl fun s _ ↦ hterm s]
    have hprod_sum :
        (∑ s : Finset (Fin ℓ), ∏ i ∈ s, ((signVal (x (u, i)) : ℂ) * (signVal (x (v, i)) : ℂ))) =
          ∏ i : Fin ℓ, (1 + (signVal (x (u, i)) : ℂ) * (signVal (x (v, i)) : ℂ)) := by
      have h := Finset.prod_one_add (s := (Finset.univ : Finset (Fin ℓ)))
        (f := fun i ↦ (signVal (x (u, i)) : ℂ) * (signVal (x (v, i)) : ℂ))
      rw [h]
      refine Finset.sum_congr ?_ fun s _ ↦ rfl
      ext s; simp
    rw [hprod_sum]
    have hfac : ∀ i : Fin ℓ,
        (1 + (signVal (x (u, i)) : ℂ) * (signVal (x (v, i)) : ℂ)) =
          if x (u, i) = x (v, i) then (2 : ℂ) else 0 := by
      intro i
      cases h1 : x (u, i) <;> cases h2 : x (v, i) <;>
        simp [Cslib.BitString.signVal] <;> norm_num
    rw [Finset.prod_congr rfl fun i _ ↦ hfac i]
    by_cases heq : (fun i : Fin ℓ ↦ x (u, i)) = (fun i : Fin ℓ ↦ x (v, i))
    · have hpt : ∀ i : Fin ℓ, x (u, i) = x (v, i) := fun i ↦ congrFun heq i
      simp only [hpt, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hne : (2 : ℂ) ^ ℓ ≠ 0 := pow_ne_zero ℓ (by norm_num)
      exact (inv_mul_cancel₀ hne).symm
    · simp only [heq, ↓reduceIte]
      have hex : ∃ i : Fin ℓ, x (u, i) ≠ x (v, i) := by
        by_contra hall; push Not at hall; exact heq (funext hall)
      rcases hex with ⟨i₀, hi₀⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀]), mul_zero]
  · simp only [hxy, ↓reduceIte]
    have h0 : ∀ s : Finset (Fin ℓ), pauliZPow (binaryEdgeZMask ℓ u v s) x y = 0 := fun s ↦ by
      rw [pauliZPow_apply]; simp [hxy]
    simp [h0]

/-- Exact Pauli support size of a single binary edge projector is `2^ℓ = k` (Sec. 4.1,
line 963: `k` Pauli terms per edge, of which `k - 1` are non-identity). -/
theorem pauliSupportCount_binaryEdgeEqProj {V : Type*} [Fintype V] [DecidableEq V] (ℓ : ℕ)
    {u v : V} (huv : u ≠ v) :
    pauliSupportCount (binaryEdgeEqProj ℓ u v) = 2 ^ ℓ := by
  have hcoeff : ∀ a b : V × Fin ℓ → Bool,
      pauliCoeff (binaryEdgeEqProj ℓ u v) a b =
        if a = 0 ∧ ∃ s : Finset (Fin ℓ), b = binaryEdgeZMask ℓ u v s then
          ((2 : ℂ) ^ ℓ)⁻¹
        else 0 := by
    intro a b
    rw [binaryEdgeEqProj_eq_pauliZ_sum ℓ huv, pauliCoeff_smul, pauliCoeff_sum]
    have hpt : ∀ s : Finset (Fin ℓ),
        pauliCoeff (pauliZPow (binaryEdgeZMask ℓ u v s)) a b =
          if a = 0 ∧ b = binaryEdgeZMask ℓ u v s then 1 else 0 := fun s ↦ by
      rw [pauliCoeff_pauliZPow]
    rw [Finset.sum_congr rfl fun s _ ↦ hpt s]
    by_cases hcond : a = 0 ∧ ∃ s : Finset (Fin ℓ), b = binaryEdgeZMask ℓ u v s
    · rcases hcond with ⟨rfl, ⟨s₀, rfl⟩⟩
      have hinj : ∀ s : Finset (Fin ℓ),
          binaryEdgeZMask ℓ u v s₀ = binaryEdgeZMask ℓ u v s ↔ s = s₀ := by
        intro s
        constructor
        · intro h
          ext i
          have hi := congrFun h (u, i)
          simpa [binaryEdgeZMask] using hi.symm
        · rintro rfl; rfl
      have hsimp : ∀ s : Finset (Fin ℓ),
          (if (0 : V × Fin ℓ → Bool) = 0 ∧ binaryEdgeZMask ℓ u v s₀ = binaryEdgeZMask ℓ u v s
            then (1 : ℂ) else 0) = if s = s₀ then 1 else 0 := fun s ↦ by
        simp [hinj s]
      rw [Finset.sum_congr rfl fun s _ ↦ hsimp s]
      simp
    · simp only [hcond, ↓reduceIte]
      have hzero : ∀ s : Finset (Fin ℓ),
          (if a = 0 ∧ b = binaryEdgeZMask ℓ u v s then (1 : ℂ) else 0) = 0 := fun s ↦ by
        have hnot : ¬ (a = 0 ∧ b = binaryEdgeZMask ℓ u v s) := fun h ↦ hcond ⟨h.1, s, h.2⟩
        simp [hnot]
      simp [hzero]
  have hne2 : ((2 : ℂ) ^ ℓ)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero ℓ (by norm_num))
  let P : (V × Fin ℓ → Bool) × (V × Fin ℓ → Bool) → Prop :=
    fun p ↦ p.1 = 0 ∧ ∃ s : Finset (Fin ℓ), p.2 = binaryEdgeZMask ℓ u v s
  have hP : ∀ p, pauliCoeff (binaryEdgeEqProj ℓ u v) p.1 p.2 ≠ 0 ↔ P p := by
    intro ⟨a, b⟩
    rw [hcoeff]
    dsimp only [P]
    split_ifs with hc
    · exact ⟨fun _ ↦ hc, fun _ ↦ hne2⟩
    · exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hc⟩
  rw [pauliSupportCount_eq_card_filter _ P hP]
  have hfilter :
      Finset.univ.filter P =
      Finset.univ.image
        (fun s : Finset (Fin ℓ) ↦ ((0 : V × Fin ℓ → Bool), binaryEdgeZMask ℓ u v s)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, s, rfl⟩; exact ⟨s, rfl, rfl⟩
    · rintro ⟨s, rfl, rfl⟩; exact ⟨rfl, s, rfl⟩
  rw [hfilter, Finset.card_image_of_injective]
  · simp
  · intro s₁ s₂ h
    have h2 : binaryEdgeZMask ℓ u v s₁ = binaryEdgeZMask ℓ u v s₂ := (Prod.mk.inj h).2
    ext i
    have hi := congrFun h2 (u, i)
    simpa [binaryEdgeZMask] using hi

/-- Edge equality projector lifted to unordered edges `Sym2 V`. -/
noncomputable def binaryEdgeEqProjSym2 {V : Type*} [Fintype V] (ℓ : ℕ) :
    Sym2 V → Matrix (V × Fin ℓ → Bool) (V × Fin ℓ → Bool) ℂ :=
  Sym2.lift
    ⟨fun u v ↦ binaryEdgeEqProj ℓ u v,
     fun u v ↦ by
       ext x y
       simp only [binaryEdgeEqProj, Matrix.diagonal_apply]
       by_cases hxy : x = y
       · subst hxy
         simp only [↓reduceIte, eq_comm]
       · simp [hxy]⟩

/-- Binary-encoded Max-$k$-colorable subgraph cost Hamiltonian for `k = 2^ℓ`
(Sec. 4.1, Eq. (15) `eq:costHamBin`, line 956):
`H = |E| I - ∑_{(u,v) ∈ E} ∑_{j=0}^{2^ℓ-1} |ℰ(j)ℰ(j)⟩⟨ℰ(j)ℰ(j)|`. -/
noncomputable def binaryMaxKColorHam {V : Type*} [Fintype V] (ℓ : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix (V × Fin ℓ → Bool) (V × Fin ℓ → Bool) ℂ :=
  (G.edgeFinset.card : ℂ) • (1 : Matrix (V × Fin ℓ → Bool) (V × Fin ℓ → Bool) ℂ) -
    ∑ e ∈ G.edgeFinset, binaryEdgeEqProjSym2 ℓ e

/-- `binaryMaxKColorHam ℓ G` faithfully equals `costHamiltonian` of `maxKColorCost G` composed
with the binary decoding map `(binaryEncodeMulti V ℓ).symm` (Sec. 4.1, Eq. (15)). -/
theorem binaryMaxKColorHam_eq_costHamiltonian {V : Type*} [Fintype V] (ℓ : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    binaryMaxKColorHam ℓ G =
      costHamiltonian fun x : V × Fin ℓ → Bool ↦
        maxKColorCost G ((binaryEncodeMulti V ℓ).symm x) := by
  ext x y
  rw [binaryMaxKColorHam, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.sum_apply,
    costHamiltonian_apply, smul_eq_mul]
  have hedge : ∀ e : Sym2 V,
      binaryEdgeEqProjSym2 ℓ e x y =
        if x = y then
          (if edgeColorNe ((binaryEncodeMulti V ℓ).symm x) e = false then (1 : ℂ) else 0)
        else 0 := by
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [binaryEdgeEqProjSym2, Sym2.lift_mk, binaryEdgeEqProj, Matrix.diagonal_apply,
        edgeColorNe_mk, decide_eq_false_iff_not, not_not]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte]
        have hiff : (fun i : Fin ℓ ↦ x (u, i)) = (fun i : Fin ℓ ↦ x (v, i)) ↔
            (binaryEncodeMulti V ℓ).symm x u = (binaryEncodeMulti V ℓ).symm x v := by
          simp only [binaryEncodeMulti, Equiv.coe_fn_symm_mk]
          exact (binaryEncode ℓ).symm.injective.eq_iff.symm
        simp only [hiff]
      · simp [hxy]
  rw [Finset.sum_congr rfl fun e _ ↦ hedge e]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, mul_one, maxKColorCost_eq_card_sub_eq]
    push_cast
    simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
  · simp [hxy]

/-- `binaryMaxKColorHam ℓ G` is Hermitian. -/
theorem binaryMaxKColorHam_isHermitian {V : Type*} [Fintype V] (ℓ : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (binaryMaxKColorHam ℓ G).IsHermitian := by
  rw [binaryMaxKColorHam_eq_costHamiltonian]
  exact costHamiltonian_isHermitian _

/-- Explicit `k = 4` (`ℓ = 2`) edge Pauli-`Z` operator
`(3/4) I - (1/4) Z_{u,0}Z_{v,0} - (1/4) Z_{u,1}Z_{v,1} - (1/4) Z_{u,0}Z_{v,0}Z_{u,1}Z_{v,1}`
(Sec. 4.1, line 961). -/
noncomputable def binaryK4EdgeTerm {V : Type*} [Fintype V] [DecidableEq V] :
    Sym2 V → Matrix (V × Fin 2 → Bool) (V × Fin 2 → Bool) ℂ :=
  Sym2.lift
    ⟨fun u v ↦
      ((3 / 4 : ℂ) • (1 : Matrix (V × Fin 2 → Bool) (V × Fin 2 → Bool) ℂ)) -
        ((1 / 4 : ℂ) • (singleQubitZ (u, (0 : Fin 2)) * singleQubitZ (v, (0 : Fin 2)))) -
        ((1 / 4 : ℂ) • (singleQubitZ (u, (1 : Fin 2)) * singleQubitZ (v, (1 : Fin 2)))) -
        ((1 / 4 : ℂ) • (singleQubitZ (u, (0 : Fin 2)) * singleQubitZ (v, (0 : Fin 2)) *
          singleQubitZ (u, (1 : Fin 2)) * singleQubitZ (v, (1 : Fin 2)))),
     fun u v ↦ by
       have hcomm : ∀ a b : V × Fin 2,
           singleQubitZ a * singleQubitZ b = singleQubitZ b * singleQubitZ a :=
         fun a b ↦ (singleQubitZ_commute a b).eq
       have h4 :
           singleQubitZ (u, (0 : Fin 2)) * singleQubitZ (v, (0 : Fin 2)) *
             singleQubitZ (u, (1 : Fin 2)) * singleQubitZ (v, (1 : Fin 2)) =
           singleQubitZ (v, (0 : Fin 2)) * singleQubitZ (u, (0 : Fin 2)) *
             singleQubitZ (v, (1 : Fin 2)) * singleQubitZ (u, (1 : Fin 2)) := by
         calc
           singleQubitZ (u, (0 : Fin 2)) * singleQubitZ (v, (0 : Fin 2)) *
               singleQubitZ (u, (1 : Fin 2)) * singleQubitZ (v, (1 : Fin 2))
               = (singleQubitZ (v, (0 : Fin 2)) * singleQubitZ (u, (0 : Fin 2))) *
                   (singleQubitZ (u, (1 : Fin 2)) * singleQubitZ (v, (1 : Fin 2))) := by
                 rw [hcomm (u, 0) (v, 0), Matrix.mul_assoc]
           _ = (singleQubitZ (v, (0 : Fin 2)) * singleQubitZ (u, (0 : Fin 2))) *
                   (singleQubitZ (v, (1 : Fin 2)) * singleQubitZ (u, (1 : Fin 2))) := by
                 rw [hcomm (u, 1) (v, 1)]
           _ = singleQubitZ (v, (0 : Fin 2)) * singleQubitZ (u, (0 : Fin 2)) *
                 singleQubitZ (v, (1 : Fin 2)) * singleQubitZ (u, (1 : Fin 2)) := by
                 simp [Matrix.mul_assoc]
       dsimp only
       rw [h4, hcomm (u, 0) (v, 0), hcomm (u, 1) (v, 1)]⟩

/-- Verbatim `k = 4` (`ℓ = 2`) Pauli-`Z` formula of Section 4.1 (line 961):
`H = ∑_{(u,v) ∈ E} ((3/4) I - (1/4) Z_{u,0}Z_{v,0} - (1/4) Z_{u,1}Z_{v,1} -
(1/4) Z_{u,0}Z_{v,0}Z_{u,1}Z_{v,1})`. -/
theorem binaryMaxKColorHam_k4_formula {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    binaryMaxKColorHam 2 G = ∑ e ∈ G.edgeFinset, binaryK4EdgeTerm e := by
  have hedge : ∀ e ∈ G.edgeFinset,
      (1 : Matrix (V × Fin 2 → Bool) (V × Fin 2 → Bool) ℂ) - binaryEdgeEqProjSym2 2 e =
        binaryK4EdgeTerm e := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := G.ne_of_adj (G.mem_edgeFinset.mp he)
      simp only [binaryEdgeEqProjSym2, binaryK4EdgeTerm, Sym2.lift_mk]
      ext x y
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, binaryEdgeEqProj,
        Matrix.diagonal_apply, smul_eq_mul]
      have hZpair : ∀ (i : Fin 2),
          (singleQubitZ (u, i) * singleQubitZ (v, i)) x y =
            if x = y then (signVal (x (u, i)) : ℂ) * (signVal (x (v, i)) : ℂ) else 0 := by
        intro i
        rw [Matrix.mul_apply]
        simp_rw [singleQubitZ_apply]
        by_cases hxy : x = y
        · subst hxy
          simp [mul_ite, ite_mul]
        · simp only [hxy, ↓reduceIte]
          refine Finset.sum_eq_zero fun z _ ↦ ?_
          by_cases hxz : x = z
          · subst hxz; simp [hxy]
          · simp [hxz]
      have hZ4 :
          (singleQubitZ (u, (0 : Fin 2)) * singleQubitZ (v, (0 : Fin 2)) *
            singleQubitZ (u, (1 : Fin 2)) * singleQubitZ (v, (1 : Fin 2))) x y =
            if x = y then
              (signVal (x (u, 0)) : ℂ) * (signVal (x (v, 0)) : ℂ) *
                (signVal (x (u, 1)) : ℂ) * (signVal (x (v, 1)) : ℂ)
            else 0 := by
        have hassoc :
            singleQubitZ (u, (0 : Fin 2)) * singleQubitZ (v, (0 : Fin 2)) *
              singleQubitZ (u, (1 : Fin 2)) * singleQubitZ (v, (1 : Fin 2)) =
            (singleQubitZ (u, (0 : Fin 2)) * singleQubitZ (v, (0 : Fin 2))) *
              (singleQubitZ (u, (1 : Fin 2)) * singleQubitZ (v, (1 : Fin 2))) := by
          simp [Matrix.mul_assoc]
        rw [hassoc, Matrix.mul_apply]
        have hZpair_all : ∀ (a b : V × Fin 2 → Bool) (i : Fin 2),
            (singleQubitZ (u, i) * singleQubitZ (v, i)) a b =
              if a = b then (signVal (a (u, i)) : ℂ) * (signVal (a (v, i)) : ℂ) else 0 := by
          intro a b i
          rw [Matrix.mul_apply]
          simp_rw [singleQubitZ_apply]
          by_cases hab : a = b
          · subst hab; simp [mul_ite, ite_mul]
          · simp only [hab, ↓reduceIte]
            refine Finset.sum_eq_zero fun z _ ↦ ?_
            by_cases haz : a = z
            · subst haz; simp [hab]
            · simp [haz]
        simp_rw [hZpair_all _ _ 0, hZpair_all _ _ 1]
        by_cases hxy : x = y
        · subst hxy
          simp [mul_ite, ite_mul]
          ring
        · simp only [hxy, ↓reduceIte]
          refine Finset.sum_eq_zero fun z _ ↦ ?_
          by_cases hxz : x = z
          · subst hxz; simp [hxy]
          · simp [hxz]
      rw [hZpair 0, hZpair 1, hZ4]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte]
        have hfun : ((fun i : Fin 2 ↦ x (u, i)) = fun i : Fin 2 ↦ x (v, i)) ↔
            (x (u, 0) = x (v, 0) ∧ x (u, 1) = x (v, 1)) := by
          constructor
          · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
          · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> assumption
        simp only [hfun]
        cases h0 : x (u, 0) <;> cases h1 : x (v, 0) <;>
          cases h2 : x (u, 1) <;> cases h3 : x (v, 1) <;>
          simp [Cslib.BitString.signVal] <;> norm_num
      · simp [hxy]
  rw [binaryMaxKColorHam]
  have h1sum :
      (G.edgeFinset.card : ℂ) • (1 : Matrix (V × Fin 2 → Bool) (V × Fin 2 → Bool) ℂ) =
        ∑ _e ∈ G.edgeFinset, (1 : Matrix (V × Fin 2 → Bool) (V × Fin 2 → Bool) ℂ) := by
    ext a b
    simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply]
  rw [h1sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl hedge

/-- Exact `2ℓ`-locality of `binaryMaxKColorHam ℓ G` for `ℓ ≥ 1` and nonempty edge set
(Sec. 4.1, line 963; Table 1, Binary / Gray column: `2 ⌈log₂ d⌉`-local). -/
theorem hasExactQubitLocality_binaryMaxKColorHam {V : Type*} [Fintype V] [DecidableEq V]
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (G : SimpleGraph V) [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) :
    HasExactQubitLocality (2 * ℓ) (binaryMaxKColorHam ℓ G) := by
  have hloc : IsLocalQubitOp (2 * ℓ) (binaryMaxKColorHam ℓ G) := by
    rw [isLocalQubitOp_iff]
    intro a b hne
    rw [binaryMaxKColorHam, pauliCoeff_sub, pauliCoeff_smul, pauliCoeff_sum, pauliCoeff_one] at hne
    by_cases h0 : a = 0 ∧ b = 0
    · rcases h0 with ⟨rfl, rfl⟩
      simp [pauliWeight_zero_right, Cslib.BitString.weight]
    · simp only [h0, ↓reduceIte, mul_zero, zero_sub, neg_ne_zero] at hne
      obtain ⟨e, he, hce⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := G.ne_of_adj (G.mem_edgeFinset.mp he)
        simp only [binaryEdgeEqProjSym2, Sym2.lift_mk] at hce
        rw [binaryEdgeEqProj_eq_pauliZ_sum ℓ huv, pauliCoeff_smul, pauliCoeff_sum] at hce
        have hsum_ne :
            (∑ s : Finset (Fin ℓ), pauliCoeff (pauliZPow (binaryEdgeZMask ℓ u v s)) a b) ≠ 0 :=
          right_ne_zero_of_mul hce
        obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
        rw [pauliCoeff_pauliZPow] at hs
        have hab : a = 0 ∧ b = binaryEdgeZMask ℓ u v s := by
          by_contra hc; exact hs (by simp [hc])
        rcases hab with ⟨rfl, rfl⟩
        rw [pauliWeight_zero_left]
        have hsub :
            (Finset.univ.filter fun p : V × Fin ℓ ↦ binaryEdgeZMask ℓ u v s p = true) ⊆
              ({u, v} : Finset V) ×ˢ (Finset.univ : Finset (Fin ℓ)) := by
          intro ⟨w, i⟩ hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, binaryEdgeZMask,
            decide_eq_true_eq, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
            and_true] at hw ⊢
          exact hw.1
        calc
          weight (binaryEdgeZMask ℓ u v s)
              ≤ (({u, v} : Finset V) ×ˢ (Finset.univ : Finset (Fin ℓ))).card :=
                Finset.card_le_card hsub
          _ = ({u, v} : Finset V).card * ℓ := by simp [Finset.card_product]
          _ = 2 * ℓ := by rw [Finset.card_pair huv]
  rw [hasExactQubitLocality_iff]
  refine ⟨hloc, ?_⟩
  obtain ⟨e₀, he₀⟩ := hE
  induction e₀ using Sym2.ind with
  | _ u₀ v₀ =>
    have huv₀ : u₀ ≠ v₀ := G.ne_of_adj (G.mem_edgeFinset.mp he₀)
    let b₀ : V × Fin ℓ → Bool := binaryEdgeZMask ℓ u₀ v₀ Finset.univ
    refine ⟨0, b₀, ?_, ?_⟩
    · have hb0_ne : b₀ ≠ 0 := by
        intro h
        have h0 := congrFun h (u₀, ⟨0, by omega⟩)
        simp [b₀, binaryEdgeZMask] at h0
      have heval : ∀ e ∈ G.edgeFinset,
          pauliCoeff (binaryEdgeEqProjSym2 ℓ e) 0 b₀ =
            if e = s(u₀, v₀) then ((2 : ℂ) ^ ℓ)⁻¹ else 0 := by
        intro e he
        induction e using Sym2.ind with
        | _ u v =>
          have huv : u ≠ v := G.ne_of_adj (G.mem_edgeFinset.mp he)
          simp only [binaryEdgeEqProjSym2, Sym2.lift_mk]
          rw [binaryEdgeEqProj_eq_pauliZ_sum ℓ huv, pauliCoeff_smul, pauliCoeff_sum]
          by_cases hse : s(u, v) = s(u₀, v₀)
          · simp only [hse, ↓reduceIte]
            have hmask_eq : ∀ s : Finset (Fin ℓ),
                binaryEdgeZMask ℓ u v s = b₀ ↔ s = Finset.univ := by
              intro s
              have huv_set : ∀ w : V, (w = u ∨ w = v) ↔ (w = u₀ ∨ w = v₀) := by
                rcases Sym2.eq_iff.mp hse with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · intro w; rfl
                · intro w; exact or_comm
              constructor
              · intro h
                ext i
                have hi := congrFun h (u₀, i)
                have hu0 : u₀ = u ∨ u₀ = v := (huv_set u₀).mpr (Or.inl rfl)
                simpa [b₀, binaryEdgeZMask, hu0] using hi
              · rintro rfl
                ext ⟨w, i⟩
                simp [b₀, binaryEdgeZMask, huv_set w]
            have hpt : ∀ s : Finset (Fin ℓ),
                pauliCoeff (pauliZPow (binaryEdgeZMask ℓ u v s)) 0 b₀ =
                  if s = Finset.univ then 1 else 0 := by
              intro s
              rw [pauliCoeff_pauliZPow]
              simp only [true_and]
              by_cases hs : s = Finset.univ
              · subst hs
                simp [(hmask_eq _).mpr rfl]
              · have hne : b₀ ≠ binaryEdgeZMask ℓ u v s :=
                  fun h ↦ hs ((hmask_eq s).mp h.symm)
                simp [hs, hne]
            rw [Finset.sum_congr rfl fun s _ ↦ hpt s]
            simp
          · simp only [hse, ↓reduceIte]
            have hzero : ∀ s : Finset (Fin ℓ),
                pauliCoeff (pauliZPow (binaryEdgeZMask ℓ u v s)) 0 b₀ = 0 := by
              intro s
              rw [pauliCoeff_pauliZPow]
              have hne : b₀ ≠ binaryEdgeZMask ℓ u v s := by
                intro h
                have hu0 : u₀ = u ∨ u₀ = v := by
                  have := congrFun h (u₀, ⟨0, by omega⟩)
                  simp only [b₀, binaryEdgeZMask, true_or, Finset.mem_univ, and_self,
                    decide_true, true_eq_decide_iff] at this
                  exact this.1
                have hv0 : v₀ = u ∨ v₀ = v := by
                  have := congrFun h (v₀, ⟨0, by omega⟩)
                  simp only [b₀, binaryEdgeZMask, or_true, Finset.mem_univ, and_self,
                    decide_true, true_eq_decide_iff] at this
                  exact this.1
                apply hse
                rcases hu0 with rfl | rfl <;> rcases hv0 with rfl | rfl
                · exact absurd rfl huv₀
                · rfl
                · exact Sym2.eq_swap
                · exact absurd rfl huv₀
              simp [hne]
            simp [hzero]
      rw [binaryMaxKColorHam, pauliCoeff_sub, pauliCoeff_smul, pauliCoeff_sum, pauliCoeff_one,
        Finset.sum_congr rfl heval, Finset.sum_ite_eq']
      simp only [hb0_ne, he₀, and_false, ↓reduceIte, mul_zero, zero_sub, neg_ne_zero]
      exact inv_ne_zero (pow_ne_zero ℓ (by norm_num))
    · rw [pauliWeight_zero_left]
      have hf : (Finset.univ.filter fun p : V × Fin ℓ ↦ b₀ p = true) =
          ({u₀, v₀} : Finset V) ×ˢ (Finset.univ : Finset (Fin ℓ)) := by
        ext ⟨w, i⟩
        simp [b₀, binaryEdgeZMask]
      rw [Cslib.BitString.weight, hf, Finset.card_product, Finset.card_pair huv₀,
        Finset.card_univ, Fintype.card_fin]

/-- Exact `1`-locality of the transverse-field mixer `qubitTransverseMixer (V × Fin ℓ)` for the
binary encoding whenever `V` is nonempty and `1 ≤ ℓ` (Sec. 4.1, line 944; Table 1). -/
theorem hasExactQubitLocality_binaryMixer (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V]
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    HasExactQubitLocality 1 (qubitTransverseMixer (V × Fin ℓ)) := by
  have : Nonempty (V × Fin ℓ) := ⟨(Classical.arbitrary V, ⟨0, by omega⟩)⟩
  exact hasExactQubitLocality_qubitTransverseMixer (V × Fin ℓ)

end BinaryCostHamiltonian

/-! ### SWAP Counterexample and Reversible Affine Group `AGL(ℓ, 𝔽₂)` (Lines 985–992) -/

section AffineAndSwap

/-- Bit-swap permutation `SWAP_{a, b}` on `Fin ℓ → Bool`. -/
def swapBitsPerm {ℓ : ℕ} (a b : Fin ℓ) : Equiv.Perm (Fin ℓ → Bool) where
  toFun x i := x (Equiv.swap a b i)
  invFun x i := x (Equiv.swap a b i)
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp

/-- Controlled-NOT permutation `CNOT_{c → t}` on `Fin ℓ → Bool`: flips target bit `t` iff control
bit `c` is `true` (Sec. 4.1, line 986). -/
def cnotPerm {ℓ : ℕ} (c t : Fin ℓ) (hct : c ≠ t) : Equiv.Perm (Fin ℓ → Bool) where
  toFun x i := if i = t then xor (x t) (x c) else x i
  invFun x i := if i = t then xor (x t) (x c) else x i
  left_inv x := by
    ext i
    by_cases hi : i = t
    · subst hi
      simp only [↓reduceIte, hct]
      cases x i <;> cases x c <;> rfl
    · simp [hi]
  right_inv x := by
    ext i
    by_cases hi : i = t
    · subst hi
      simp only [↓reduceIte, hct]
      cases x i <;> cases x c <;> rfl
    · simp [hi]

/-- Exact 3-CNOT decomposition of `SWAP_{a, b}` (Sec. 4.1, line 986):
`SWAP_{a, b} = CNOT_{a → b} ∘ CNOT_{b → a} ∘ CNOT_{a → b}`. -/
theorem swapBitsPerm_eq_three_cnots {ℓ : ℕ} {a b : Fin ℓ} (hab : a ≠ b) :
    swapBitsPerm a b =
      cnotPerm a b hab * cnotPerm b a hab.symm * cnotPerm a b hab := by
  ext x i
  simp only [swapBitsPerm, cnotPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk]
  by_cases ha : i = a
  · subst ha
    simp only [Equiv.swap_apply_left, hab, ↓reduceIte]
    cases x i <;> cases x b <;> rfl
  · by_cases hb : i = b
    · subst hb
      simp only [Equiv.swap_apply_right, hab, hab.symm, ↓reduceIte]
      cases x a <;> cases x i <;> rfl
    · simp [Equiv.swap_apply_of_ne_of_ne ha hb, ha, hb]

/-- Section 4.1 counterexample (line 990): applying `U = SWAP_{1,2}` (indexed `0, 1` on `Fin 3`)
maps `Z₂ Z₃` (indexed `Z₁ Z₂`) to `Z₁ Z₃` (indexed `Z₀ Z₂`). -/
theorem gaugeTransform_swap01_Z1Z2 :
    gaugeTransform (permMatrix (swapBitsPerm (0 : Fin 3) 1))
        (singleQubitZ (1 : Fin 3) * singleQubitZ (2 : Fin 3)) =
      singleQubitZ (0 : Fin 3) * singleQubitZ (2 : Fin 3) := by
  have hmulZ : ∀ (i j : Fin 3) (a b : Fin 3 → Bool),
      (singleQubitZ i * singleQubitZ j) a b =
        if a = b then (signVal (a i) : ℂ) * (signVal (a j) : ℂ) else 0 := by
    intro i j a b
    rw [Matrix.mul_apply]
    simp_rw [singleQubitZ_apply]
    by_cases hab : a = b
    · subst hab; simp [mul_ite, ite_mul]
    · simp only [hab, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases haz : a = z
      · subst haz; simp [hab]
      · simp [haz]
  ext x y
  rw [gaugeTransform_permMatrix_apply, hmulZ 1 2, hmulZ 0 2]
  by_cases hxy : x = y
  · subst hxy
    have hsw2 : Equiv.swap (0 : Fin 3) 1 2 = 2 :=
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    simp [swapBitsPerm, hsw2]
  · have hne : swapBitsPerm (0 : Fin 3) 1 x ≠ swapBitsPerm (0 : Fin 3) 1 y :=
      fun h ↦ hxy ((swapBitsPerm (0 : Fin 3) 1).injective h)
    simp [hxy, hne]

/-- Consequence of the SWAP counterexample (line 990): `SWAP_{1,2}† (Z₂ Z₃) SWAP_{1,2}` is NOT a
scalar multiple (in particular not a sign flip) of `Z₂ Z₃`. -/
theorem gaugeTransform_swap01_Z1Z2_ne_smul (c : ℂ) :
    gaugeTransform (permMatrix (swapBitsPerm (0 : Fin 3) 1))
        (singleQubitZ (1 : Fin 3) * singleQubitZ (2 : Fin 3)) ≠
      c • (singleQubitZ (1 : Fin 3) * singleQubitZ (2 : Fin 3)) := by
  have hmulZ : ∀ (i j : Fin 3) (a : Fin 3 → Bool),
      (singleQubitZ i * singleQubitZ j) a a = (signVal (a i) : ℂ) * (signVal (a j) : ℂ) := by
    intro i j a
    rw [Matrix.mul_apply]
    simp_rw [singleQubitZ_apply]
    simp [mul_ite, ite_mul]
  rw [gaugeTransform_swap01_Z1Z2]
  intro h
  have h1 := congrArg (fun M : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ ↦
      M (fun i ↦ decide (i = 0)) (fun i ↦ decide (i = 0))) h
  have h0 := congrArg (fun M : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ ↦ M 0 0) h
  have h1' : (-1 : ℂ) = c := by
    simpa [Matrix.smul_apply, smul_eq_mul, hmulZ, Cslib.BitString.signVal] using h1
  have h0' : (1 : ℂ) = c := by
    simpa [Matrix.smul_apply, smul_eq_mul, hmulZ, Cslib.BitString.signVal,
      Bool.zero_eq_false] using h0
  have : (-1 : ℂ) = 1 := h1'.trans h0'.symm
  norm_num at this

/-- Subgroup of `Equiv.Perm (Fin ℓ → Bool)` generated by single-qubit bitflips `X_j` and
two-qubit `CNOT_{c → t}` gates (Sec. 4.1, lines 985–986). -/
def xAndCnotSubgroup (ℓ : ℕ) : Subgroup (Equiv.Perm (Fin ℓ → Bool)) :=
  Subgroup.closure
    ({ p | ∃ j : Fin ℓ, p = bitflipPerm (fun i ↦ decide (i = j)) } ∪
      { p | ∃ (c t : Fin ℓ) (hct : c ≠ t), p = cnotPerm c t hct })

/-- Equivalence `Bool ≃ ZMod 2` identifying `false ↔ 0` and `true ↔ 1`, preserving XOR/addition. -/
def boolEquivZMod2 : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := decide (z = 1)
  left_inv b := by cases b <;> decide
  right_inv z := by
    rcases z with ⟨_ | _ | n, hn⟩
    · rfl
    · rfl
    · exact absurd hn (Nat.not_lt.mpr (Nat.le_add_left 2 n))

private lemma boolEquivZMod2_xor (a b : Bool) :
    boolEquivZMod2 (xor a b) = boolEquivZMod2 a + boolEquivZMod2 b := by
  cases a <;> cases b <;> decide

/-- Vector-space equivalence `(Fin ℓ → Bool) ≃ (Fin ℓ → ZMod 2)`. -/
def bitStringEquivZMod2 (ℓ : ℕ) : (Fin ℓ → Bool) ≃ (Fin ℓ → ZMod 2) :=
  Equiv.piCongrRight fun _ ↦ boolEquivZMod2

/-- Linear bijection on `Fin ℓ → Bool` induced by an invertible matrix `A ∈ GL(ℓ, 𝔽₂)`
(with `A.det ≠ 0`). -/
noncomputable def linearPermZMod2 {ℓ : ℕ} (A : Matrix (Fin ℓ) (Fin ℓ) (ZMod 2))
    (hA : A.det ≠ 0) : Equiv.Perm (Fin ℓ → Bool) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  let eMat : Equiv.Perm (Fin ℓ → ZMod 2) :=
    { toFun := fun v ↦ A *ᵥ v
      invFun := fun v ↦ A⁻¹ *ᵥ v
      left_inv := fun v ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hunit, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hunit, Matrix.one_mulVec] }
  (bitStringEquivZMod2 ℓ).trans (eMat.trans (bitStringEquivZMod2 ℓ).symm)

/-- Affine bijection `x ↦ A x + b` on `Fin ℓ → Bool` (identified with `𝔽₂^ℓ`) for invertible
`A ∈ GL(ℓ, 𝔽₂)` and shift `b : Fin ℓ → Bool` (Sec. 4.1, line 985). -/
noncomputable def affinePermZMod2 {ℓ : ℕ} (A : Matrix (Fin ℓ) (Fin ℓ) (ZMod 2))
    (hA : A.det ≠ 0) (b : Fin ℓ → Bool) : Equiv.Perm (Fin ℓ → Bool) :=
  bitflipPerm b * linearPermZMod2 A hA

/-- Every bitflip permutation `bitflipPerm b` belongs to `xAndCnotSubgroup ℓ`. -/
theorem bitflipPerm_mem_xAndCnotSubgroup {ℓ : ℕ} (b : Fin ℓ → Bool) :
    bitflipPerm b ∈ xAndCnotSubgroup ℓ := by
  have hdecomp : ∀ s : Finset (Fin ℓ),
      bitflipPerm (fun i ↦ decide (i ∈ s)) ∈ xAndCnotSubgroup ℓ := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      have h1 : bitflipPerm (fun _ : Fin ℓ ↦ false) = 1 := by
        ext x i; simp [bitflipPerm_apply, Bool.zero_eq_false]
      simpa using h1 ▸ (xAndCnotSubgroup ℓ).one_mem
    | insert j s hj ih =>
      have hmul :
          bitflipPerm (fun i ↦ decide (i ∈ insert j s)) =
            bitflipPerm (fun i ↦ decide (i = j)) * bitflipPerm (fun i ↦ decide (i ∈ s)) := by
        ext x i
        simp only [Equiv.Perm.mul_apply, bitflipPerm_apply, Pi.add_apply, Finset.mem_insert]
        by_cases hij : i = j
        · subst hij
          simp only [true_or, decide_true, hj, decide_false]
          cases x i <;> decide
        · by_cases his : i ∈ s <;> simp [hij, his, Bool.zero_eq_false]
      rw [hmul]
      refine (xAndCnotSubgroup ℓ).mul_mem ?_ ih
      exact Subgroup.subset_closure (Or.inl ⟨j, rfl⟩)
  have hb : b = fun i ↦ decide (i ∈ Finset.univ.filter fun j ↦ b j = true) := by
    ext i; cases hbi : b i <;> simp [hbi]
  rw [hb]
  exact hdecomp _

/-- Every affine bijection `x ↦ A x + b` on `𝔽₂^ℓ` decomposes into single-qubit `X` and two-qubit
`CNOT` gates (Sec. 4.1, lines 985–986). Proved via Mathlib's transvection decomposition
`Matrix.diagonal_transvection_induction_of_det_ne_zero`. -/
theorem affinePermZMod2_mem_xAndCnotSubgroup {ℓ : ℕ} (A : Matrix (Fin ℓ) (Fin ℓ) (ZMod 2))
    (hA : A.det ≠ 0) (b : Fin ℓ → Bool) :
    affinePermZMod2 A hA b ∈ xAndCnotSubgroup ℓ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [affinePermZMod2]
  refine (xAndCnotSubgroup ℓ).mul_mem (bitflipPerm_mem_xAndCnotSubgroup b) ?_
  have hZ2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by
    intro z
    rcases z with ⟨_ | _ | n, hn⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hn (Nat.not_lt.mpr (Nat.le_add_left 2 n))
  let P : Matrix (Fin ℓ) (Fin ℓ) (ZMod 2) → Prop :=
    fun M ↦ ∀ hM : M.det ≠ 0, linearPermZMod2 M hM ∈ xAndCnotSubgroup ℓ
  have hP : P A := by
    refine Matrix.diagonal_transvection_induction_of_det_ne_zero P A hA ?_ ?_ ?_
    · intro D hD _
      have hD1 : D = 1 := by
        ext i
        have hprod : ∏ j : Fin ℓ, D j ≠ 0 := by simpa [Matrix.det_diagonal] using hD
        have hne : D i ≠ 0 := fun h0 ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ i) h0)
        rcases hZ2 (D i) with h0 | h1
        · exact absurd h0 hne
        · exact h1
      have h1 : linearPermZMod2 (Matrix.diagonal D) hD = 1 := by
        ext x i
        simp [linearPermZMod2, hD1, bitStringEquivZMod2]
      rw [h1]
      exact (xAndCnotSubgroup ℓ).one_mem
    · intro t ht
      rcases hZ2 t.c with hc0 | hc1
      · have h1 : linearPermZMod2 t.toMatrix ht = 1 := by
          ext x i
          have htm : t.toMatrix = 1 := by
            simp [Matrix.TransvectionStruct.toMatrix, hc0, Matrix.transvection]
          simp [linearPermZMod2, htm, bitStringEquivZMod2]
        rw [h1]
        exact (xAndCnotSubgroup ℓ).one_mem
      · have hcnot : linearPermZMod2 t.toMatrix ht = cnotPerm t.j t.i t.hij.symm := by
          ext x k
          simp only [linearPermZMod2, bitStringEquivZMod2, Equiv.trans_apply,
            Equiv.piCongrRight_symm_apply, Equiv.coe_fn_mk, cnotPerm, Pi.map_apply]
          have hmv :
              (t.toMatrix *ᵥ (Equiv.piCongrRight fun _ ↦ boolEquivZMod2) x) k =
                if k = t.i then boolEquivZMod2 (x t.i) + boolEquivZMod2 (x t.j)
                else boolEquivZMod2 (x k) := by
            simp only [Matrix.TransvectionStruct.toMatrix, hc1, Matrix.transvection, Matrix.mulVec,
              dotProduct, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, add_mul,
              Finset.sum_add_distrib]
            have h1sum :
                (∑ m : Fin ℓ, (if k = m then (1 : ZMod 2) else 0) *
                  (Equiv.piCongrRight fun _ ↦ boolEquivZMod2) x m) = boolEquivZMod2 (x k) := by
              simp [ite_mul]
            rw [h1sum]
            by_cases hk : k = t.i
            · subst hk
              simp [ite_mul]
            · simp [hk, Ne.symm hk]
          rw [hmv]
          by_cases hk : k = t.i
          · subst hk
            simp only [↓reduceIte, ← boolEquivZMod2_xor, Equiv.symm_apply_apply]
          · simp [hk]
        rw [hcnot]
        exact Subgroup.subset_closure (Or.inr ⟨t.j, t.i, t.hij.symm, rfl⟩)
    · intro M N hM hN hPM hPN hMN
      have hmul : linearPermZMod2 (M * N) hMN = linearPermZMod2 M hM * linearPermZMod2 N hN := by
        ext x i
        simp [linearPermZMod2, Equiv.Perm.mul_apply, Matrix.mulVec_mulVec]
      rw [hmul]
      exact (xAndCnotSubgroup ℓ).mul_mem (hPM hM) (hPN hN)
  exact hP hA

end AffineAndSwap

/-! ### Bitwise XOR Gauge (Eq. (16)) and Remark 2 (Gray Codes) -/

section BitflipAndGrayGauges

/-- Bitwise XOR gauge `V(y) = ⊗_{v, j} X_{v, j}^{y_{v, j}}` for the binary encoding
(Sec. 4.1, Eq. (16) `eq:gaugeXfmBin`, line 1002). -/
noncomputable def binaryBitflipGauge {V : Type*} [Fintype V] (ℓ : ℕ) (y : V → Fin (2 ^ ℓ)) :
    Matrix (V × Fin ℓ → Bool) (V × Fin ℓ → Bool) ℂ :=
  pauliXPow (binaryEncodeMulti V ℓ y)

/-- Number of distinct bitwise XOR gauges equals `(2^ℓ)^|V| = k^n`, one-to-one with integer
assignments `V → Fin (2^ℓ)` (Sec. 4.1, line 995). -/
theorem binaryBitflipGauge_injective {V : Type*} [Fintype V] (ℓ : ℕ) :
    Function.Injective (binaryBitflipGauge (V := V) ℓ) := by
  intro y₁ y₂ h
  have hket := congrArg (fun M : Matrix (V × Fin ℓ → Bool) (V × Fin ℓ → Bool) ℂ ↦
      M 0 (binaryEncodeMulti V ℓ y₁)) h
  rw [binaryBitflipGauge, binaryBitflipGauge, pauliXPow_apply, pauliXPow_apply, zero_add,
    zero_add] at hket
  simp only [↓reduceIte] at hket
  have heq : binaryEncodeMulti V ℓ y₁ = binaryEncodeMulti V ℓ y₂ := by
    by_contra hne; simp [hne] at hket
  exact (binaryEncodeMulti V ℓ).injective heq

/-- Cardinality of the binary bitflip gauge family is `(2^ℓ)^|V|`. -/
theorem card_binaryBitflipGauge_range (V : Type*) [Fintype V] [DecidableEq V] (ℓ : ℕ) :
    Fintype.card (V → Fin (2 ^ ℓ)) = (2 ^ ℓ) ^ Fintype.card V := by
  simp

/-- `V(y)` maps the physical attractor `|0…0⟩` to `|ℰ(y)⟩` (Sec. 4.1, line 1002). -/
theorem binaryBitflipGauge_mulVec_zero {V : Type*} [Fintype V] [DecidableEq V] (ℓ : ℕ)
    (y : V → Fin (2 ^ ℓ)) :
    binaryBitflipGauge ℓ y *ᵥ (ket (0 : V × Fin ℓ → Bool)).ofLp =
      (ket (binaryEncodeMulti V ℓ y)).ofLp := by
  rw [binaryBitflipGauge, ← permMatrix_bitflipPerm, permMatrix_mulVec_ket]
  simp [bitflipPerm_apply]

/-- `V(y)` aligns the physical attractor `|0…0⟩` with `maxKColorCost G y` (Sec. 4.1). -/
theorem ketExpectation_gaugeTransform_binaryBitflipGauge {V : Type*} [Fintype V] [DecidableEq V]
    (ℓ : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (y : V → Fin (2 ^ ℓ)) :
    ketExpectation (gaugeTransform (binaryBitflipGauge ℓ y) (binaryMaxKColorHam ℓ G)) 0 =
      (maxKColorCost G y : ℂ) := by
  rw [binaryMaxKColorHam_eq_costHamiltonian, binaryBitflipGauge, ← permMatrix_bitflipPerm]
  simp [bitflipPerm_apply]

/-- `V(y)` flips Pauli signs only, preserving Pauli support size and exact `2ℓ`-locality of
`binaryMaxKColorHam ℓ G` (Sec. 4.1, lines 1007–1009). -/
theorem binaryBitflipGauge_preserves_locality {V : Type*} [Fintype V] [DecidableEq V]
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (G : SimpleGraph V) [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty)
    (y : V → Fin (2 ^ ℓ)) :
    HasExactQubitLocality (2 * ℓ)
        (gaugeTransform (binaryBitflipGauge ℓ y) (binaryMaxKColorHam ℓ G)) ∧
      pauliSupportCount (gaugeTransform (binaryBitflipGauge ℓ y) (binaryMaxKColorHam ℓ G)) =
        pauliSupportCount (binaryMaxKColorHam ℓ G) := by
  rw [binaryBitflipGauge]
  exact ⟨(hasExactQubitLocality_gaugeTransform_pauliXPow_iff _ _ _).mpr
      (hasExactQubitLocality_binaryMaxKColorHam hℓ G hE),
    pauliSupportCount_gaugeTransform_pauliXPow _ _⟩

/-- `V(y)` leaves the binary transverse-field mixer and uniform initial state `|+⟩^{⊗ ℓ n}`
invariant (Sec. 4.1). -/
theorem binaryBitflipGauge_mixer_and_initial_invariant {V : Type*} [Fintype V] [DecidableEq V]
    (ℓ : ℕ) (y : V → Fin (2 ^ ℓ)) :
    gaugeTransform (binaryBitflipGauge ℓ y) (qubitTransverseMixer (V × Fin ℓ)) =
        qubitTransverseMixer (V × Fin ℓ) ∧
      binaryBitflipGauge ℓ y *ᵥ (qubitUniformState (V × Fin ℓ)).ofLp =
        (qubitUniformState (V × Fin ℓ)).ofLp :=
  ⟨gaugeTransform_pauliXPow_qubitTransverseMixer _, pauliXPow_mulVec_qubitUniformState _⟩

/-- Forward linear map of the binary reflected Gray code on `Fin ℓ → Bool`:
`g_i = b_i ⊕ b_{i+1}` for `i + 1 < ℓ` and `g_{ℓ - 1} = b_{ℓ - 1}` (Remark 2, lines 1020–1023). -/
def grayForward {ℓ : ℕ} (b : Fin ℓ → Bool) (i : Fin ℓ) : Bool :=
  if h : i.val + 1 < ℓ then xor (b i) (b ⟨i.val + 1, h⟩) else b i

/-- Inverse map of the binary reflected Gray code: `b_i = ⊕_{j ≥ i} g_j`. -/
def grayInverse {ℓ : ℕ} (g : Fin ℓ → Bool) (i : Fin ℓ) : Bool :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ i.val ≤ j.val), g j

private lemma bool_xor_eq_add (a b : Bool) : xor a b = a + b := by
  cases a <;> cases b <;> rfl

private lemma grayInverse_step {ℓ : ℕ} (g : Fin ℓ → Bool) (i : Fin ℓ) (h : i.val + 1 < ℓ) :
    grayInverse g i = g i + grayInverse g ⟨i.val + 1, h⟩ := by
  rw [grayInverse, grayInverse]
  have hset :
      (Finset.univ.filter fun j : Fin ℓ ↦ i.val ≤ j.val) =
        insert i (Finset.univ.filter fun j : Fin ℓ ↦ i.val + 1 ≤ j.val) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : i ∉ Finset.univ.filter fun j : Fin ℓ ↦ i.val + 1 ≤ j.val := by
    simp
  rw [hset, Finset.sum_insert hnotmem]

/-- Binary reflected Gray code linear automorphism on `Fin ℓ → Bool` (Remark 2). -/
def grayCodeEquiv (ℓ : ℕ) : (Fin ℓ → Bool) ≃ (Fin ℓ → Bool) where
  toFun := grayForward
  invFun := grayInverse
  left_inv b := by
    ext i
    have hdown : ∀ k : ℕ, (hk : k < ℓ) →
        grayInverse (grayForward b) ⟨ℓ - 1 - k, by omega⟩ = b ⟨ℓ - 1 - k, by omega⟩ := by
      intro k
      induction k with
      | zero =>
        intro hk
        rw [grayInverse]
        have hset :
            (Finset.univ.filter fun j : Fin ℓ ↦ ℓ - 1 - 0 ≤ j.val) = {⟨ℓ - 1, by omega⟩} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          omega
        rw [hset, Finset.sum_singleton, grayForward]
        have hnot : ¬ (ℓ - 1 + 1 < ℓ) := by omega
        simp [hnot]
      | succ m ih =>
        intro hk
        have hlt : ℓ - 1 - (m + 1) + 1 < ℓ := by omega
        have hstep := grayInverse_step (grayForward b) ⟨ℓ - 1 - (m + 1), by omega⟩ hlt
        have hidx : (⟨ℓ - 1 - (m + 1) + 1, hlt⟩ : Fin ℓ) = ⟨ℓ - 1 - m, by omega⟩ := by
          ext; dsimp; omega
        rw [hstep, hidx, ih (by omega), grayForward]
        simp only [hlt, ↓reduceDIte, bool_xor_eq_add, hidx, add_assoc]
        cases b ⟨ℓ - 1 - (m + 1), by omega⟩ <;> cases b ⟨ℓ - 1 - m, by omega⟩ <;> decide
    have hi := hdown (ℓ - 1 - i.val) (by omega)
    have hidx : (⟨ℓ - 1 - (ℓ - 1 - i.val), by omega⟩ : Fin ℓ) = i := by
      ext; dsimp; omega
    simpa [hidx] using hi
  right_inv g := by
    ext i
    rw [grayForward]
    by_cases h : i.val + 1 < ℓ
    · simp only [h, ↓reduceDIte, bool_xor_eq_add]
      rw [grayInverse_step g i h, add_assoc]
      cases g i <;> cases grayInverse g ⟨i.val + 1, h⟩ <;> decide
    · simp only [h, ↓reduceDIte, grayInverse]
      have hset : (Finset.univ.filter fun j : Fin ℓ ↦ i.val ≤ j.val) = {i} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hset, Finset.sum_singleton]

/-- Binary reflected Gray code encoding `Fin (2^ℓ) ≃ (Fin ℓ → Bool)` (Remark 2, lines 1020–1023). -/
def grayEncode (ℓ : ℕ) : Fin (2 ^ ℓ) ≃ (Fin ℓ → Bool) :=
  (binaryEncode ℓ).trans (grayCodeEquiv ℓ)

/-- `grayEncode ℓ 0 = 0`, so the all-zeros attractor `|0…0⟩` is valid in the Gray encoding. -/
@[simp]
theorem grayEncode_zero (ℓ : ℕ) : grayEncode ℓ 0 = 0 := by
  ext i
  simp only [grayEncode, Equiv.trans_apply, binaryEncode_zero, grayCodeEquiv, Equiv.coe_fn_mk,
    grayForward, Pi.zero_apply]
  split_ifs <;> rfl

/-- Defining Gray-code property (Remark 2): consecutive integer codewords `j` and `j + 1`
(`j + 1 < 2^ℓ`) differ in exactly one bit (`weight (grayEncode ℓ j + grayEncode ℓ (j + 1)) = 1`). -/
theorem grayEncode_adjacent_hammingDist {ℓ j : ℕ} (hj : j + 1 < 2 ^ ℓ) :
    weight (grayEncode ℓ ⟨j, by omega⟩ + grayEncode ℓ ⟨j + 1, hj⟩) = 1 := by
  -- Let `r` be the least bit index where `j` has a `0` (trailing ones count).
  have hex : ∃ r : Fin ℓ, j.testBit r.val = false := by
    by_contra hall
    push Not at hall
    have hall_true : ∀ i : Fin ℓ, j.testBit i.val = true := fun i ↦
      Bool.eq_true_of_not_eq_false (hall i)
    have hge : 2 ^ ℓ - 1 ≤ j := by
      have h1 : ∀ n : ℕ, (∀ i < n, j.testBit i = true) → 2 ^ n - 1 ≤ j % 2 ^ n := by
        intro n
        induction n with
        | zero => intro _; simp [Nat.mod_one]
        | succ m ih =>
          intro hm
          have hsub := ih fun i hi ↦ hm i (Nat.lt_succ_of_lt hi)
          have htop : j.testBit m = true := hm m (Nat.lt_succ_self m)
          rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at htop
          have hmod_step : j % 2 ^ (m + 1) = j % 2 ^ m + 2 ^ m * ((j / 2 ^ m) % 2) := by
            have hd := Nat.div_add_mod (j % 2 ^ (m + 1)) (2 ^ m)
            have h1' : (j % 2 ^ (m + 1)) % 2 ^ m = j % 2 ^ m :=
              Nat.mod_mod_of_dvd j (pow_dvd_pow 2 (Nat.le_succ m))
            have h2' : (j % 2 ^ (m + 1)) / 2 ^ m = (j / 2 ^ m) % 2 := by
              rw [pow_succ, Nat.mod_mul_right_div_self]
            rw [h1', h2'] at hd
            omega
          rw [hmod_step, htop, pow_succ]
          omega
      have hle := h1 ℓ fun i hi ↦ hall_true ⟨i, hi⟩
      exact hle.trans (Nat.mod_le j (2 ^ ℓ))
    omega
  classical
  have hex_nat : ∃ k : ℕ, k < ℓ ∧ j.testBit k = false :=
    let ⟨r₀, hr₀⟩ := hex; ⟨r₀.val, r₀.isLt, hr₀⟩
  let r : ℕ := Nat.find hex_nat
  have hr_spec : r < ℓ ∧ j.testBit r = false := Nat.find_spec hex_nat
  have hr_lt : r < ℓ := hr_spec.1
  have hr_zero : j.testBit r = false := hr_spec.2
  have hr_min : ∀ i < r, j.testBit i = true := fun i hi ↦
    Bool.eq_true_of_not_eq_false fun hf ↦
      Nat.find_min hex_nat hi ⟨lt_trans hi hr_lt, hf⟩
  have hmod_r : j % 2 ^ r = 2 ^ r - 1 := by
    have h1 : ∀ n : ℕ, (∀ i < n, j.testBit i = true) → j % 2 ^ n = 2 ^ n - 1 := by
      intro n
      induction n with
      | zero => intro _; simp [Nat.mod_one]
      | succ m ih =>
        intro hm
        have hsub := ih fun i hi ↦ hm i (Nat.lt_succ_of_lt hi)
        have htop : j.testBit m = true := hm m (Nat.lt_succ_self m)
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at htop
        have hmod_step : j % 2 ^ (m + 1) = j % 2 ^ m + 2 ^ m * ((j / 2 ^ m) % 2) := by
          have hd := Nat.div_add_mod (j % 2 ^ (m + 1)) (2 ^ m)
          have h1' : (j % 2 ^ (m + 1)) % 2 ^ m = j % 2 ^ m :=
            Nat.mod_mod_of_dvd j (pow_dvd_pow 2 (Nat.le_succ m))
          have h2' : (j % 2 ^ (m + 1)) / 2 ^ m = (j / 2 ^ m) % 2 := by
            rw [pow_succ, Nat.mod_mul_right_div_self]
          rw [h1', h2'] at hd
          omega
        rw [hmod_step, hsub, htop, pow_succ]
        have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
        omega
    exact h1 r hr_min
  have hdiv_r_even : (j / 2 ^ r) % 2 = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hr_zero
    omega
  have hjp1_decomp : j + 1 = (j / 2 ^ r + 1) * 2 ^ r := by
    have hd := Nat.div_add_mod j (2 ^ r)
    have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
    rw [hmod_r] at hd
    have hrhs : 2 ^ r * (j / 2 ^ r) + 2 ^ r = (j / 2 ^ r + 1) * 2 ^ r := by ring
    omega
  have hdiff : ∀ i : Fin ℓ,
      (binaryEncode ℓ ⟨j, by omega⟩ i) + (binaryEncode ℓ ⟨j + 1, hj⟩ i) = decide (i.val ≤ r) := by
    intro i
    simp only [binaryEncode, Cslib.BitString.equivFin_symm_apply]
    by_cases hi : i.val < r
    · have h1 : j.testBit i.val = true := hr_min i.val hi
      have h2 : (j + 1).testBit i.val = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not, hjp1_decomp]
        have hdvd : 2 ^ (i.val + 1) ∣ 2 ^ r := pow_dvd_pow 2 hi
        rcases hdvd with ⟨q, hq⟩
        have hdiv : ((j / 2 ^ r + 1) * 2 ^ r) / 2 ^ i.val = (j / 2 ^ r + 1) * (2 * q) := by
          have hmul : (j / 2 ^ r + 1) * 2 ^ r = (j / 2 ^ r + 1) * (2 * q) * 2 ^ i.val := by
            rw [hq, pow_succ]; ring
          rw [hmul, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (by positivity))]
        have heven : ((j / 2 ^ r + 1) * (2 * q)) % 2 = 0 := by
          rw [show (j / 2 ^ r + 1) * (2 * q) = 2 * ((j / 2 ^ r + 1) * q) by ring,
            Nat.mul_mod_right]
        rw [hdiv, heven]
        decide
      have hle : i.val ≤ r := hi.le
      rw [h1, h2]
      simp [hle, Bool.zero_eq_false]
    · by_cases heq : i.val = r
      · rw [heq]
        have h2 : (j + 1).testBit r = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, hjp1_decomp,
            Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (by positivity))]
          omega
        rw [hr_zero, h2, show decide (r ≤ r) = true by simp]
        decide
      · have hgt : r < i.val := by omega
        have hnotle : ¬ i.val ≤ r := by omega
        have hpow_eq : 2 ^ i.val = 2 ^ r * 2 ^ (i.val - r) := by
          rw [← pow_add, Nat.add_sub_cancel' hgt.le]
        have h1pos : 1 ≤ i.val - r := by omega
        have h2dvd : 2 ∣ 2 ^ (i.val - r) := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h1pos
          rw [hk, pow_add, pow_one]; exact dvd_mul_right 2 _
        have hdiv_eq : (j + 1) / 2 ^ i.val = j / 2 ^ i.val := by
          rw [hpow_eq, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hjp1_decomp,
            Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (by positivity))]
          rcases h2dvd with ⟨q, hq⟩
          have hqpos : 0 < q := by
            have : 0 < 2 ^ (i.val - r) := by positivity
            omega
          have hqdiv : j / 2 ^ r = 2 * ((j / 2 ^ r) / 2) := by omega
          rw [hq, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
          congr 1
          omega
        have hbit_eq : (j + 1).testBit i.val = j.testBit i.val := by
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv_eq]
        rw [hbit_eq]
        simp only [hnotle, decide_false]
        cases j.testBit i.val <;> decide
  have hgray_diff :
      grayEncode ℓ ⟨j, by omega⟩ + grayEncode ℓ ⟨j + 1, hj⟩ =
        fun i : Fin ℓ ↦ decide (i = ⟨r, hr_lt⟩) := by
    ext i
    simp only [Pi.add_apply, grayEncode, Equiv.trans_apply, grayCodeEquiv, Equiv.coe_fn_mk,
      grayForward]
    by_cases h : i.val + 1 < ℓ
    · simp only [h, ↓reduceDIte, bool_xor_eq_add]
      have hcomm :
          (binaryEncode ℓ ⟨j, by omega⟩ i + binaryEncode ℓ ⟨j, by omega⟩ ⟨i.val + 1, h⟩) +
            (binaryEncode ℓ ⟨j + 1, hj⟩ i + binaryEncode ℓ ⟨j + 1, hj⟩ ⟨i.val + 1, h⟩) =
          (binaryEncode ℓ ⟨j, by omega⟩ i + binaryEncode ℓ ⟨j + 1, hj⟩ i) +
            (binaryEncode ℓ ⟨j, by omega⟩ ⟨i.val + 1, h⟩ +
              binaryEncode ℓ ⟨j + 1, hj⟩ ⟨i.val + 1, h⟩) := by
        cases binaryEncode ℓ ⟨j, by omega⟩ i <;>
          cases binaryEncode ℓ ⟨j, by omega⟩ ⟨i.val + 1, h⟩ <;>
          cases binaryEncode ℓ ⟨j + 1, hj⟩ i <;>
          cases binaryEncode ℓ ⟨j + 1, hj⟩ ⟨i.val + 1, h⟩ <;> decide
      rw [hcomm, hdiff i, hdiff ⟨i.val + 1, h⟩]
      by_cases hir : i = ⟨r, hr_lt⟩
      · subst hir
        have h1 : ¬ (r + 1 ≤ r) := by omega
        simp [h1, Bool.zero_eq_false]
      · have hiv : i.val ≠ r := fun heq ↦ hir (Fin.ext heq)
        by_cases hlt : i.val < r
        · have h1 : i.val ≤ r := hlt.le
          have h2 : i.val + 1 ≤ r := hlt
          simp only [hir, h1, h2, decide_true, decide_false]
          decide
        · have h1 : ¬ i.val ≤ r := by omega
          have h2 : ¬ i.val + 1 ≤ r := by omega
          simp [hir, h1, h2, Bool.zero_eq_false]
    · simp only [h, ↓reduceDIte]
      rw [hdiff i]
      have hi_top : i.val = ℓ - 1 := by omega
      by_cases hir : i = ⟨r, hr_lt⟩
      · subst hir; simp
      · have hiv : i.val ≠ r := fun heq ↦ hir (Fin.ext heq)
        have hnotle : ¬ i.val ≤ r := by omega
        simp [hir, hnotle]
  rw [hgray_diff]
  simp [Cslib.BitString.weight, Finset.filter_eq']

/-- Multi-vertex Gray encoding `(V → Fin (2^ℓ)) ≃ (V × Fin ℓ → Bool)` (Remark 2). -/
def grayEncodeMulti (V : Type*) (ℓ : ℕ) : (V → Fin (2 ^ ℓ)) ≃ (V × Fin ℓ → Bool) where
  toFun y p := grayEncode ℓ (y p.1) p.2
  invFun x v := (grayEncode ℓ).symm (fun i ↦ x (v, i))
  left_inv y := by ext v; simp
  right_inv x := by ext ⟨v, i⟩; simp

/-- Bitflip gauge for the Gray encoding: `V_Gray(y) = ⊗_{v, j} X_{v, j}^{(ℰ_Gray(y))_{v, j}}`
(Remark 2, lines 1020–1023). -/
noncomputable def grayBitflipGauge {V : Type*} [Fintype V] (ℓ : ℕ) (y : V → Fin (2 ^ ℓ)) :
    Matrix (V × Fin ℓ → Bool) (V × Fin ℓ → Bool) ℂ :=
  pauliXPow (grayEncodeMulti V ℓ y)

/-- Remark 2 summary theorem: the Gray-encoded Max-$k$-colorable subgraph cost Hamiltonian and
bitflip gauge satisfy all NDAR criteria (`|0…0⟩` valid, `V_Gray(y) |0…0⟩ = |ℰ_Gray(y)⟩`,
attractor expectation equals `maxKColorCost G y`, Pauli support and locality are preserved,
and the transverse-field mixer is invariant). -/
theorem gray_ndar_compatibility {V : Type*} [Fintype V] [DecidableEq V] (ℓ : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (y : V → Fin (2 ^ ℓ)) :
    let H_gray : Matrix (V × Fin ℓ → Bool) (V × Fin ℓ → Bool) ℂ :=
      costHamiltonian fun x ↦ maxKColorCost G ((grayEncodeMulti V ℓ).symm x)
    grayEncodeMulti V ℓ 0 = 0 ∧
    grayBitflipGauge ℓ y *ᵥ (ket (0 : V × Fin ℓ → Bool)).ofLp =
      (ket (grayEncodeMulti V ℓ y)).ofLp ∧
    ketExpectation (gaugeTransform (grayBitflipGauge ℓ y) H_gray) 0 = (maxKColorCost G y : ℂ) ∧
    pauliSupportCount (gaugeTransform (grayBitflipGauge ℓ y) H_gray) = pauliSupportCount H_gray ∧
    gaugeTransform (grayBitflipGauge ℓ y) (qubitTransverseMixer (V × Fin ℓ)) =
      qubitTransverseMixer (V × Fin ℓ) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext ⟨v, i⟩; simp [grayEncodeMulti]
  · rw [grayBitflipGauge, ← permMatrix_bitflipPerm, permMatrix_mulVec_ket]
    simp [bitflipPerm_apply]
  · rw [grayBitflipGauge, ← permMatrix_bitflipPerm]
    simp [bitflipPerm_apply]
  · exact pauliSupportCount_gaugeTransform_pauliXPow _ _
  · exact gaugeTransform_pauliXPow_qubitTransverseMixer _

/-- Unconditional non-degenerate intended-domain witness for Section 4.1 and Remark 2:
`k = 4` (`ℓ = 2`) binary and Gray coloring on the triangle graph `K_3` (`6` qubits), verifying
exact 4-locality of `binaryMaxKColorHam`, verbatim `k = 4` Pauli expansion, 1-local mixer,
bitflip-gauge alignment to optimal cost `3`, SWAP non-sign-flip counterexample, and Gray
adjacent Hamming distance `1`. -/
theorem binary_k4_k3_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    let y : Fin 3 → Fin (2 ^ 2) := fun v ↦ ⟨v.val, by omega⟩
    HasExactQubitLocality 4 (binaryMaxKColorHam 2 G) ∧
    HasExactQubitLocality 1 (qubitTransverseMixer (Fin 3 × Fin 2)) ∧
    binaryMaxKColorHam 2 G = ∑ e ∈ G.edgeFinset, binaryK4EdgeTerm e ∧
    ketExpectation (gaugeTransform (binaryBitflipGauge 2 y) (binaryMaxKColorHam 2 G)) 0 = 3 ∧
    pauliSupportCount (binaryEdgeEqProj (V := Fin 3) 2 0 1) = 4 ∧
    weight (grayEncode 2 ⟨1, by decide⟩ + grayEncode 2 ⟨2, by decide⟩) = 1 := by
  dsimp only
  refine ⟨hasExactQubitLocality_binaryMaxKColorHam (ℓ := 2) (by norm_num)
      (⊤ : SimpleGraph (Fin 3)) ⟨s(0, 1), by decide⟩,
    hasExactQubitLocality_binaryMixer (Fin 3) (by norm_num),
    binaryMaxKColorHam_k4_formula ⊤, ?_,
    pauliSupportCount_binaryEdgeEqProj 2 (by decide),
    grayEncode_adjacent_hammingDist (ℓ := 2) (j := 1) (by decide)⟩
  rw [ketExpectation_gaugeTransform_binaryBitflipGauge]
  have hproper : maxKColorCost (⊤ : SimpleGraph (Fin 3))
      (fun v : Fin 3 ↦ (⟨v.val, by omega⟩ : Fin (2 ^ 2))) =
      ((⊤ : SimpleGraph (Fin 3)).edgeFinset.card : ℝ) := by
    rw [maxKColorCost_eq_edgeCount_iff]
    intro u v huv heq
    apply huv
    have hv : u.val = v.val := by simpa using congrArg Fin.val heq
    exact Fin.ext hv
  rw [hproper]
  have hcard : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
  rw [hcard]
  norm_num

end BitflipAndGrayGauges

end Papers.arxiv_2606_28234
