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

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2604_15307.AffineIncidenceAndGirth

/-!
# Block-Constant Transpose Kernel, Base Right-Inverse Certificate, and Exact Rank

Base-quotient `(3 Q - 2) \times (3 Q - 2)` right-inverse certificates for `HasConstBlockKer`,
exact binary matrix rank `\mathrm{rank}(H) = 3 P - 2`, and CSS logical qubit dimension
`6 P + 4` for `(3, 12)` affine permutation matrix (APM) CSS codes, for Kenta Kasai, *Heuristic
Search for Minimum-Distance Upper-Bound Witnesses in Quantum APM-LDPC Codes*
(`arXiv:2604.15307v1`), proved under standard Lean axioms.

## Main declarations

* `constBlockVec`, `HasConstBlockKer`: block-constant check vectors and the property
  `\mathrm{Ker}(H^{\mathsf T}) = \{ \mathrm{constBlockVec}(w) : w_0 + w_1 + w_2 = 0 \}`.
* `mulVec_transpose_aff6_apply`, `mulVec_aff6_apply`: sparse column-evaluation formulas for
  `(3, 12)` affine APM check matrices and their transposes.
* `baseToRest`, `checkBaseInv`, `hasConstBlockKer_of_baseInv`: decidable
  `(3 Q - 2) \times (3 Q - 2)` right-inverse certificate establishing `HasConstBlockKer` at a base
  quotient `Q`.
* `rank_eq_of_hasConstBlockKer`, `css_finrank_codeX_sub_dual_eq`, `css_finrank_logical_quotient_eq`:
  exact parity-check matrix rank `\mathrm{rank}(H) = 3 P - 2` and CSS logical dimension
  `6 P + 4`.

## Source correspondence

* Section 7, Example 7.1 (`ub_en.tex` line 1421) and Example 7.7 (`ub_en.tex` lines 1612--1617):
  exact ranks `\mathrm{rank}(H_X) = \mathrm{rank}(H_Z) = 3 P - 2` (`646` for `P = 216`, `2302`
  for `P = 768`) and logical qubit dimension `k = 6 P + 4` (`1300` for `P = 216`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_15307

open Matrix Finset

private lemma finProdFinEquiv_divNat {m n : ℕ} (p : Fin m × Fin n) :
    (finProdFinEquiv p).divNat = p.1 :=
  congrArg Prod.fst ((finProdFinEquiv_symm_apply (finProdFinEquiv p)).symm.trans
    (finProdFinEquiv.symm_apply_apply p))

private lemma finProdFinEquiv_modNat {m n : ℕ} (p : Fin m × Fin n) :
    (finProdFinEquiv p).modNat = p.2 :=
  congrArg Prod.snd ((finProdFinEquiv_symm_apply (finProdFinEquiv p)).symm.trans
    (finProdFinEquiv.symm_apply_apply p))

/-! ### Block-constant transpose kernels and affine matrix evaluation -/

/-- Block-constant check vector assigning `w i` to every check `(i, r)` in block `i`. -/
@[expose] def constBlockVec (Q : ℕ) (w : Fin 3 → ZMod 2) : Fin (3 * Q) → ZMod 2 :=
  fun row ↦ w row.divNat

/-- Defining equation for `constBlockVec`. -/
theorem constBlockVec_def (Q : ℕ) (w : Fin 3 → ZMod 2) :
    constBlockVec Q w = fun row ↦ w row.divNat := by
  unfold constBlockVec
  rfl

/-- Coordinate evaluation of `constBlockVec`. -/
@[simp]
theorem constBlockVec_apply (Q : ℕ) (w : Fin 3 → ZMod 2) (row : Fin (3 * Q)) :
    constBlockVec Q w row = w row.divNat := by
  rw [constBlockVec_def]

/-- Property asserting that `\mathrm{Ker}(H^{\mathsf T})` consists solely of zero-sum block-constant
vectors `constBlockVec Q w` with `w 0 + w 1 + w 2 = 0`. -/
def HasConstBlockKer {Q : ℕ} (H : Matrix (Fin (3 * Q)) (Fin (2 * 6 * Q)) (ZMod 2)) : Prop :=
  ∀ v : Fin (3 * Q) → ZMod 2, Hᵀ *ᵥ v = 0 →
    ∃ w : Fin 3 → ZMod 2, w 0 + w 1 + w 2 = 0 ∧ v = constBlockVec Q w

/-- Defining equation for `HasConstBlockKer`. -/
theorem hasConstBlockKer_def {Q : ℕ}
    (H : Matrix (Fin (3 * Q)) (Fin (2 * 6 * Q)) (ZMod 2)) :
    HasConstBlockKer H =
      (∀ v : Fin (3 * Q) → ZMod 2, Hᵀ *ᵥ v = 0 →
        ∃ w : Fin 3 → ZMod 2, w 0 + w 1 + w 2 = 0 ∧ v = constBlockVec Q w) := by
  unfold HasConstBlockKer
  rfl

/-- Characterization of `HasConstBlockKer`. -/
@[simp]
theorem hasConstBlockKer_iff {Q : ℕ}
    (H : Matrix (Fin (3 * Q)) (Fin (2 * 6 * Q)) (ZMod 2)) :
    HasConstBlockKer H ↔
      ∀ v : Fin (3 * Q) → ZMod 2, Hᵀ *ᵥ v = 0 →
        ∃ w : Fin 3 → ZMod 2, w 0 + w 1 + w 2 = 0 ∧ v = constBlockVec Q w := by
  rw [hasConstBlockKer_def]

/-- Coordinate evaluation of `H^{\mathsf T} v` for a `(3, 12)` affine APM check matrix. -/
theorem mulVec_transpose_aff6_apply {Q : ℕ} [NeZero Q] (B : AffineAPMFamily 6 Q)
    (aF aFInv bF aG aGInv bG : Fin 6 → ℕ)
    (hspec : ∀ u : Fin 6, (B.aF (u.val : ZMod 6) : ZMod Q) = (aF u : ZMod Q) ∧
      B.bF (u.val : ZMod 6) = (bF u : ZMod Q) ∧
      (B.aG (u.val : ZMod 6) : ZMod Q) = (aG u : ZMod Q) ∧
      B.bG (u.val : ZMod 6) = (bG u : ZMod Q))
    (hinvF : ∀ u : Fin 6, (aF u * aFInv u) % Q = 1 % Q)
    (hinvG : ∀ u : Fin 6, (aG u * aGInv u) % Q = 1 % Q)
    (isZ : Bool) (v : Fin (3 * Q) → ZMod 2) (k : Fin 12) (t : Fin Q) :
    ((if isZ then (B.toAPMFamily.toCSSDecomposition 3 (by decide)).HZ
      else (B.toAPMFamily.toCSSDecomposition 3 (by decide)).HX)ᵀ *ᵥ v)
        (finProdFinEquiv (k, t)) =
      ∑ i : Fin 3,
        let p := (affEdgeParams Q aF aFInv bF aG aGInv bG isZ i k).2
        v (activeRowEquiv 3 Q (i, ⟨affEval Q p.1 p.2 t.val, Nat.mod_lt _ (NeZero.pos Q)⟩)) := by
  let H := if isZ then (B.toAPMFamily.toCSSDecomposition 3 (by decide)).HZ
    else (B.toAPMFamily.toCSSDecomposition 3 (by decide)).HX
  change (∑ c : Fin (3 * Q), H c (finProdFinEquiv (k, t)) * v c) = _
  rw [← (activeRowEquiv 3 Q).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let p := (affEdgeParams Q aF aFInv bF aG aGInv bG isZ i k).2
  let r₀ : Fin Q := ⟨affEval Q p.1 p.2 t.val, Nat.mod_lt _ (NeZero.pos Q)⟩
  rw [Finset.sum_eq_single r₀ (fun r _ hr ↦ ?_) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  · have h1 : H (activeRowEquiv 3 Q (i, r₀)) (finProdFinEquiv (k, t)) = 1 := by
      rw [hmat_entry_iff_chk B aF aFInv bF aG aGInv bG hspec hinvF hinvG isZ]
      rw [activeRowEquiv_apply, finProdFinEquiv_divNat, finProdFinEquiv_modNat,
        finProdFinEquiv_divNat, finProdFinEquiv_modNat]
    rw [h1, one_mul]
  · have hne1 : H (activeRowEquiv 3 Q (i, r)) (finProdFinEquiv (k, t)) ≠ 1 := fun h1 ↦ by
      have heq := (hmat_entry_iff_chk B aF aFInv bF aG aGInv bG hspec hinvF hinvG isZ
        (activeRowEquiv 3 Q (i, r)) (finProdFinEquiv (k, t))).mp h1
      rw [activeRowEquiv_apply, finProdFinEquiv_divNat, finProdFinEquiv_modNat,
        finProdFinEquiv_divNat, finProdFinEquiv_modNat] at heq
      exact hr (Fin.ext heq)
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1)
        (H (activeRowEquiv 3 Q (i, r)) (finProdFinEquiv (k, t))) with h0 | h1
    · rw [h0, zero_mul]
    · exact absurd h1 hne1

/-- Coordinate evaluation of `H z` for a `(3, 12)` affine APM check matrix. -/
theorem mulVec_aff6_apply {Q : ℕ} [NeZero Q] (B : AffineAPMFamily 6 Q)
    (aF aFInv bF aG aGInv bG : Fin 6 → ℕ)
    (hspec : ∀ u : Fin 6, (B.aF (u.val : ZMod 6) : ZMod Q) = (aF u : ZMod Q) ∧
      B.bF (u.val : ZMod 6) = (bF u : ZMod Q) ∧
      (B.aG (u.val : ZMod 6) : ZMod Q) = (aG u : ZMod Q) ∧
      B.bG (u.val : ZMod 6) = (bG u : ZMod Q))
    (hinvF : ∀ u : Fin 6, (aF u * aFInv u) % Q = 1 % Q)
    (hinvG : ∀ u : Fin 6, (aG u * aGInv u) % Q = 1 % Q)
    (isZ : Bool) (z : Fin (2 * 6 * Q) → ZMod 2) (i : Fin 3) (r : Fin Q) :
    ((if isZ then (B.toAPMFamily.toCSSDecomposition 3 (by decide)).HZ
      else (B.toAPMFamily.toCSSDecomposition 3 (by decide)).HX) *ᵥ z)
        (activeRowEquiv 3 Q (i, r)) =
      ∑ k : Fin 12,
        let p := (affEdgeParams Q aF aFInv bF aG aGInv bG isZ i k).1
        z (finProdFinEquiv (k, ⟨affEval Q p.1 p.2 r.val, Nat.mod_lt _ (NeZero.pos Q)⟩)) := by
  let H := if isZ then (B.toAPMFamily.toCSSDecomposition 3 (by decide)).HZ
    else (B.toAPMFamily.toCSSDecomposition 3 (by decide)).HX
  change (∑ v : Fin (2 * 6 * Q), H (activeRowEquiv 3 Q (i, r)) v * z v) = _
  rw [← (finProdFinEquiv (m := 2 * 6) (n := Q)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let p := (affEdgeParams Q aF aFInv bF aG aGInv bG isZ i k).1
  let t₀ : Fin Q := ⟨affEval Q p.1 p.2 r.val, Nat.mod_lt _ (NeZero.pos Q)⟩
  rw [Finset.sum_eq_single t₀ (fun t _ ht ↦ ?_) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  · have h1 : H (activeRowEquiv 3 Q (i, r)) (finProdFinEquiv (k, t₀)) = 1 := by
      rw [hmat_entry_iff_var B aF aFInv bF aG aGInv bG hspec hinvF hinvG isZ]
      rw [activeRowEquiv_apply, finProdFinEquiv_divNat, finProdFinEquiv_modNat,
        finProdFinEquiv_divNat, finProdFinEquiv_modNat]
    rw [h1, one_mul]
  · have hne1 : H (activeRowEquiv 3 Q (i, r)) (finProdFinEquiv (k, t)) ≠ 1 := fun h1 ↦ by
      have heq := (hmat_entry_iff_var B aF aFInv bF aG aGInv bG hspec hinvF hinvG isZ
        (activeRowEquiv 3 Q (i, r)) (finProdFinEquiv (k, t))).mp h1
      rw [activeRowEquiv_apply, finProdFinEquiv_divNat, finProdFinEquiv_modNat,
        finProdFinEquiv_divNat, finProdFinEquiv_modNat] at heq
      exact ht (Fin.ext heq)
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1)
        (H (activeRowEquiv 3 Q (i, r)) (finProdFinEquiv (k, t))) with h0 | h1
    · rw [h0, zero_mul]
    · exact absurd h1 hne1

private lemma constBlockVec_mem_ker_transpose {Q : ℕ} [NeZero Q] (B : AffineAPMFamily 6 Q)
    (aF aFInv bF aG aGInv bG : Fin 6 → ℕ)
    (hspec : ∀ u : Fin 6, (B.aF (u.val : ZMod 6) : ZMod Q) = (aF u : ZMod Q) ∧
      B.bF (u.val : ZMod 6) = (bF u : ZMod Q) ∧
      (B.aG (u.val : ZMod 6) : ZMod Q) = (aG u : ZMod Q) ∧
      B.bG (u.val : ZMod 6) = (bG u : ZMod Q))
    (hinvF : ∀ u : Fin 6, (aF u * aFInv u) % Q = 1 % Q)
    (hinvG : ∀ u : Fin 6, (aG u * aGInv u) % Q = 1 % Q)
    (isZ : Bool) {w : Fin 3 → ZMod 2} (hw : w 0 + w 1 + w 2 = 0) :
    (if isZ then (B.toAPMFamily.toCSSDecomposition 3 (by decide)).HZ
      else (B.toAPMFamily.toCSSDecomposition 3 (by decide)).HX)ᵀ *ᵥ
        constBlockVec Q w = 0 := by
  ext col
  obtain ⟨⟨k, t⟩, rfl⟩ := (finProdFinEquiv (m := 2 * 6) (n := Q)).surjective col
  rw [mulVec_transpose_aff6_apply B aF aFInv bF aG aGInv bG hspec hinvF hinvG isZ _ k t]
  simp only [constBlockVec, activeRowEquiv_apply, finProdFinEquiv_divNat, Fin.sum_univ_three,
    Pi.zero_apply]
  exact hw

/-! ### Base quotient right-inverse certificate -/

/-- Map check index `idx < 3 * Q` skipping `(0, 0)` and `(1, 0)` to `Fin (3 * Q - 2)`. -/
@[expose] def baseToRest (Q idx : ℕ) : Option ℕ :=
  if idx = 0 ∨ idx = Q then none
  else if idx < Q then some (idx - 1)
  else some (idx - 2)

private def baseRestToIdx (Q c : ℕ) : ℕ :=
  if c < Q - 1 then c + 1 else c + 2

/-- Decidable certificate checking that the `3 * Q - 2` selected columns `cols` of `H^{(Q)}`
have a verified right inverse `invRows` (`N \times N` bitmask rows) on the `3 * Q - 2` check
coordinates skipping `(0, 0)` and `(1, 0)`. -/
@[expose] def checkBaseInv (Q : ℕ) (aF aFInv bF aG aGInv bG : Fin 6 → ℕ) (isZ : Bool)
    (cols invRows : List ℕ) : Bool :=
  let N := 3 * Q - 2
  decide (0 < Q) && decide (cols.length = N) && decide (invRows.length = N) &&
    (cols.all fun col ↦ decide (col < 12 * Q)) &&
    (invRows.all fun row ↦ decide (row < 2 ^ N)) &&
    ((List.finRange N).all fun r ↦
      let col := cols[r.val]?.getD 0
      let k : Fin 12 := ⟨(col / Q) % 12, Nat.mod_lt _ (by decide)⟩
      let t := col % Q
      let x := (List.finRange 3).foldl (fun acc (i : Fin 3) ↦
        let p := (affEdgeParams Q aF aFInv bF aG aGInv bG isZ i k).2
        let chk := i.val * Q + affEval Q p.1 p.2 t
        match baseToRest Q chk with
        | none => acc
        | some c => acc ^^^ invRows[c]?.getD 0) 0
      decide (x = 1 <<< r.val))

private lemma zmod2_foldl_xor_testBit {Q : ℕ} (invRows : List ℕ) (f : Fin 3 → ℕ) (j : ℕ) :
    (if ((List.finRange 3).foldl (fun acc (i : Fin 3) ↦
        match baseToRest Q (f i) with
        | none => acc
        | some c => acc ^^^ invRows[c]?.getD 0) 0).testBit j then (1 : ZMod 2) else 0) =
      ∑ i : Fin 3,
        match baseToRest Q (f i) with
        | none => 0
        | some c => if (invRows[c]?.getD 0).testBit j then 1 else 0 := by
  let g (i : Fin 3) : ℕ :=
    match baseToRest Q (f i) with
    | none => 0
    | some c => invRows[c]?.getD 0
  have hbit : ∀ a b : ℕ,
      (if (a ^^^ b).testBit j then (1 : ZMod 2) else 0) =
        (if a.testBit j then 1 else 0) + (if b.testBit j then 1 else 0) := fun a b ↦ by
    rw [Nat.testBit_xor]
    cases a.testBit j <;> cases b.testBit j <;> decide
  have hfr : List.finRange 3 = [0, 1, 2] := by decide
  have hfold : ((List.finRange 3).foldl (fun acc (i : Fin 3) ↦
      match baseToRest Q (f i) with
      | none => acc
      | some c => acc ^^^ invRows[c]?.getD 0) 0) =
      0 ^^^ g 0 ^^^ g 1 ^^^ g 2 := by
    rw [hfr]
    simp only [List.foldl_cons, List.foldl_nil, g]
    cases baseToRest Q (f 0) <;> cases baseToRest Q (f 1) <;> cases baseToRest Q (f 2) <;> simp
  have hm : ∀ x : Option ℕ,
      (if (match x with | none => 0 | some c => invRows[c]?.getD 0).testBit j
        then (1 : ZMod 2) else 0) =
      match x with
      | none => 0
      | some c => if (invRows[c]?.getD 0).testBit j then 1 else 0 := fun x ↦ by
    cases x <;> simp
  rw [hfold, hbit, hbit, hbit]
  simp only [Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, zero_add, Fin.sum_univ_three, g,
    hm]

private lemma sum_active_eq_sum_fin {Q N : ℕ} (restCoord : Fin N → Fin (3 * Q))
    (g : Fin N → ZMod 2) (f : Fin (3 * Q) → ZMod 2)
    (hf : ∀ i r', f (activeRowEquiv 3 Q (i, r')) =
      ∑ c : Fin N, if restCoord c = activeRowEquiv 3 Q (i, r') then g c else 0) :
    (∑ c : Fin N, g c) = ∑ i : Fin 3, ∑ r' : Fin Q, f (activeRowEquiv 3 Q (i, r')) := by
  simp_rw [hf]
  symm
  calc ∑ i : Fin 3, ∑ r' : Fin Q, ∑ c : Fin N,
        (if restCoord c = activeRowEquiv 3 Q (i, r') then g c else 0)
      = ∑ p : Fin 3 × Fin Q, ∑ c : Fin N,
          if restCoord c = activeRowEquiv 3 Q p then g c else 0 :=
        (Fintype.sum_prod_type
          (fun p : Fin 3 × Fin Q ↦ ∑ c : Fin N,
            if restCoord c = activeRowEquiv 3 Q p then g c else 0)).symm
    _ = ∑ idx : Fin (3 * Q), ∑ c : Fin N,
          if restCoord c = idx then g c else 0 :=
        Equiv.sum_comp (activeRowEquiv 3 Q)
          (fun idx ↦ ∑ c : Fin N, if restCoord c = idx then g c else 0)
    _ = ∑ c : Fin N, ∑ idx : Fin (3 * Q),
          if restCoord c = idx then g c else 0 := Finset.sum_comm
    _ = ∑ c : Fin N, g c :=
        Finset.sum_congr rfl fun c _ ↦ by
          rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ (restCoord c))]

/-- Certify `HasConstBlockKer` at a base quotient `Q` from a passing `checkBaseInv` certificate. -/
theorem hasConstBlockKer_of_baseInv {P m Q : ℕ} [NeZero P] [NeZero Q]
    (A : AffineAPMFamily 6 P) (hP : P = m * Q)
    (aF aFInv bF aG aGInv bG : Fin 6 → ℕ)
    (hspec : ∀ u : Fin 6, (A.aF (u.val : ZMod 6) : ZMod P).val = aF u ∧
      (A.bF (u.val : ZMod 6)).val = bF u ∧ (A.aG (u.val : ZMod 6) : ZMod P).val = aG u ∧
      (A.bG (u.val : ZMod 6)).val = bG u)
    (hF : ∀ u : Fin 6, (aF u : ZMod P) * aFInv u = 1)
    (hG : ∀ u : Fin 6, (aG u : ZMod P) * aGInv u = 1)
    (isZ : Bool) (cols invRows : List ℕ)
    (hcert : checkBaseInv Q aF aFInv bF aG aGInv bG isZ cols invRows = true) :
    HasConstBlockKer (if isZ then
      ((A.quotient m Q hP).toAPMFamily.toCSSDecomposition 3 (by decide)).HZ
    else ((A.quotient m Q hP).toAPMFamily.toCSSDecomposition 3 (by decide)).HX) := by
  have hdvd : Q ∣ P := hP ▸ dvd_mul_left Q m
  have hinvF : ∀ u : Fin 6, (aF u * aFInv u) % Q = 1 % Q := fun u ↦ by
    have h1 := congrArg (ZMod.castHom hdvd (ZMod Q)) (hF u)
    rw [map_mul, map_natCast, map_natCast, map_one, ← Nat.cast_mul] at h1
    have h2 := congrArg ZMod.val h1
    rwa [← Nat.cast_one (R := ZMod Q), ZMod.val_natCast, ZMod.val_natCast] at h2
  have hinvG : ∀ u : Fin 6, (aG u * aGInv u) % Q = 1 % Q := fun u ↦ by
    have h1 := congrArg (ZMod.castHom hdvd (ZMod Q)) (hG u)
    rw [map_mul, map_natCast, map_natCast, map_one, ← Nat.cast_mul] at h1
    have h2 := congrArg ZMod.val h1
    rwa [← Nat.cast_one (R := ZMod Q), ZMod.val_natCast, ZMod.val_natCast] at h2
  have hspecQ := aff6_quot_spec A hP aF bF aG bG hspec
  let B := A.quotient m Q hP
  let H := if isZ then (B.toAPMFamily.toCSSDecomposition 3 (by decide)).HZ
    else (B.toAPMFamily.toCSSDecomposition 3 (by decide)).HX
  set N := 3 * Q - 2
  have hQ : 0 < Q := NeZero.pos Q
  simp only [checkBaseInv, Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨_, hlenC⟩, hlenI⟩, hcols⟩, _⟩, hrows⟩
  let restCoord : Fin N → Fin (3 * Q) := fun c ↦
    ⟨baseRestToIdx Q c.val, by dsimp only [baseRestToIdx]; split_ifs <;> omega⟩
  let colAt : Fin N → Fin (2 * 6 * Q) := fun r ↦
    ⟨cols[r.val]'(by omega), by
      have hlt := of_decide_eq_true
        (List.all_eq_true.mp hcols (cols[r.val]'(by omega)) (List.getElem_mem _))
      omega⟩
  let M : Matrix (Fin N) (Fin N) (ZMod 2) := Matrix.of fun r c ↦ H (restCoord c) (colAt r)
  let Inv : Matrix (Fin N) (Fin N) (ZMod 2) :=
    Matrix.of fun c j ↦ if (invRows[c.val]'(by omega)).testBit j.val then 1 else 0
  have hrest_inj : Function.Injective restCoord := by
    intro c₁ c₂ h
    have hv := congrArg Fin.val h
    dsimp only [restCoord, baseRestToIdx] at hv
    apply Fin.ext
    split_ifs at hv <;> omega
  have hrest_toRest : ∀ c : Fin N, baseToRest Q (restCoord c).val = some c.val := fun c ↦ by
    dsimp only [restCoord, baseToRest, baseRestToIdx]
    by_cases hlt : c.val < Q - 1
    · rw [ite_eq_left hlt, ite_eq_right (by omega), ite_eq_left (by omega)]
      congr 1
    · rw [ite_eq_right hlt, ite_eq_right (by omega), ite_eq_right (by omega)]
      congr 1
  have htoRest_some : ∀ (idx : Fin (3 * Q)) (c : ℕ), baseToRest Q idx.val = some c →
      ∃ hc : c < N, restCoord ⟨c, hc⟩ = idx := fun idx c hs ↦ by
    dsimp only [baseToRest] at hs
    by_cases h0Q : idx.val = 0 ∨ idx.val = Q
    · rw [ite_eq_left h0Q] at hs; cases hs
    · rw [ite_eq_right h0Q] at hs
      by_cases hlt : idx.val < Q
      · rw [ite_eq_left hlt] at hs
        obtain rfl := Option.some.inj hs
        refine ⟨by omega, Fin.ext ?_⟩
        dsimp only [restCoord, baseRestToIdx]
        rw [ite_eq_left (by omega)]
        omega
      · rw [ite_eq_right hlt] at hs
        obtain rfl := Option.some.inj hs
        refine ⟨by omega, Fin.ext ?_⟩
        dsimp only [restCoord, baseRestToIdx]
        rw [ite_eq_right (by omega)]
        omega
  have hMI : M * Inv = 1 := by
    ext r j
    rw [Matrix.mul_apply, Matrix.one_apply]
    let k : Fin 12 := ⟨(colAt r).val / Q % 12, Nat.mod_lt _ (by decide)⟩
    let t : Fin Q := ⟨(colAt r).val % Q, Nat.mod_lt _ hQ⟩
    have hcol_eq : colAt r = finProdFinEquiv (k, t) := Fin.ext (by
      change (colAt r).val = t.val + Q * k.val
      dsimp only [k, t]
      have hltQ12 : (colAt r).val < Q * 12 := by
        have hlt := (colAt r).isLt
        linarith
      have hdiv : (colAt r).val / Q < 12 := Nat.div_lt_of_lt_mul hltQ12
      rw [Nat.mod_eq_of_lt hdiv, add_comm, Nat.div_add_mod])
    let f : Fin 3 → ℕ := fun i ↦
      let p := (affEdgeParams Q aF aFInv bF aG aGInv bG isZ i k).2
      i.val * Q + affEval Q p.1 p.2 t.val
    have hsum3 : (∑ c : Fin N, M r c * Inv c j) =
        ∑ i : Fin 3, match baseToRest Q (f i) with
          | none => (0 : ZMod 2)
          | some c => if (invRows[c]?.getD 0).testBit j.val then 1 else 0 := by
      have hstep1 : ∀ i : Fin 3, ∀ r' : Fin Q,
          (if H (activeRowEquiv 3 Q (i, r')) (colAt r) = 1 then
            match baseToRest Q (activeRowEquiv 3 Q (i, r')).val with
            | none => (0 : ZMod 2)
            | some c => if (invRows[c]?.getD 0).testBit j.val then 1 else 0
          else 0) =
          ∑ c : Fin N,
            if restCoord c = activeRowEquiv 3 Q (i, r') then M r c * Inv c j else 0 := by
        intro i r'
        by_cases hex : ∃ c : Fin N, restCoord c = activeRowEquiv 3 Q (i, r')
        · obtain ⟨c, hc⟩ := hex
          rw [Finset.sum_eq_single c
            (fun c' _ hne ↦ ite_eq_right fun h' ↦ hne (hrest_inj (h'.trans hc.symm)))
            (fun h ↦ False.elim (h (Finset.mem_univ _)))]
          rw [ite_eq_left hc, ← hc, hrest_toRest c]
          change (if H (restCoord c) (colAt r) = 1 then
              if (invRows[c.val]?.getD 0).testBit j.val then (1 : ZMod 2) else 0
            else 0) = H (restCoord c) (colAt r) *
              (if (invRows[c.val]'(by omega)).testBit j.val then 1 else 0)
          rw [List.getElem?_eq_getElem (by omega : c.val < invRows.length), Option.getD_some]
          rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1)
              (H (restCoord c) (colAt r)) with h0 | h1
          · rw [h0, ite_eq_right zero_ne_one, zero_mul]
          · rw [h1, ite_eq_left rfl, one_mul]
        · rw [Finset.sum_eq_zero fun c _ ↦ ite_eq_right fun hc ↦ hex ⟨c, hc⟩]
          have hnone : baseToRest Q (activeRowEquiv 3 Q (i, r')).val = none := by
            cases hs : baseToRest Q (activeRowEquiv 3 Q (i, r')).val with
            | none => rfl
            | some c =>
              obtain ⟨hc, hrc⟩ := htoRest_some _ c hs
              exact False.elim (hex ⟨⟨c, hc⟩, hrc⟩)
          rw [hnone]
          by_cases hH : H (activeRowEquiv 3 Q (i, r')) (colAt r) = 1
          · rw [ite_eq_left hH]
          · rw [ite_eq_right hH]
      have hsum_chk := sum_active_eq_sum_fin restCoord (fun c ↦ M r c * Inv c j)
        (fun idx ↦ if H idx (colAt r) = 1 then
          match baseToRest Q idx.val with
          | none => (0 : ZMod 2)
          | some c => if (invRows[c]?.getD 0).testBit j.val then 1 else 0
        else 0) hstep1
      rw [hsum_chk]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      let ri : Fin Q := ⟨affEval Q (affEdgeParams Q aF aFInv bF aG aGInv bG isZ i k).2.1
        (affEdgeParams Q aF aFInv bF aG aGInv bG isZ i k).2.2 t.val, Nat.mod_lt _ hQ⟩
      rw [Finset.sum_eq_single ri (fun r' _ hr' ↦ ite_eq_right fun h1 ↦ by
        rw [hcol_eq] at h1
        have he := (hmat_entry_iff_chk B aF aFInv bF aG aGInv bG hspecQ hinvF hinvG isZ
          (activeRowEquiv 3 Q (i, r')) (finProdFinEquiv (k, t))).mp h1
        rw [activeRowEquiv_apply, finProdFinEquiv_divNat, finProdFinEquiv_modNat,
          finProdFinEquiv_divNat, finProdFinEquiv_modNat] at he
        exact hr' (Fin.ext he)) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      have h1 : H (activeRowEquiv 3 Q (i, ri)) (colAt r) = 1 := by
        dsimp only [H]
        rw [hcol_eq, hmat_entry_iff_chk B aF aFInv bF aG aGInv bG hspecQ hinvF hinvG isZ]
        rw [activeRowEquiv_apply, finProdFinEquiv_divNat, finProdFinEquiv_modNat,
          finProdFinEquiv_divNat, finProdFinEquiv_modNat]
      rw [ite_eq_left h1, activeRowEquiv_apply]
      rw [show (finProdFinEquiv (i, ri)).val = f i by
        change ri.val + Q * i.val = i.val * Q + affEval Q _ _ t.val
        dsimp only [ri]
        ring]
    rw [hsum3, ← zmod2_foldl_xor_testBit invRows f j.val]
    have hrow_eq := of_decide_eq_true (List.all_eq_true.mp hrows r (List.mem_finRange _))
    have hk_eq : k = ⟨(cols[r.val]?.getD 0 / Q) % 12, Nat.mod_lt _ (by decide)⟩ := Fin.ext (by
      dsimp only [k, colAt]
      simp [List.getElem?_eq_getElem (by omega : r.val < cols.length)])
    have ht_eq : t.val = cols[r.val]?.getD 0 % Q := by
      dsimp only [t, colAt]
      simp [List.getElem?_eq_getElem (by omega : r.val < cols.length)]
    have hfold_eq : ((List.finRange 3).foldl (fun acc (i : Fin 3) ↦
        match baseToRest Q (f i) with
        | none => acc
        | some c => acc ^^^ invRows[c]?.getD 0) 0) = 1 <<< r.val := by
      dsimp only [f]
      rw [← hk_eq, ← ht_eq] at hrow_eq
      exact hrow_eq
    rw [hfold_eq, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases hrj : r = j
    · subst hrj; simp
    · have hne : r.val ≠ j.val := fun h ↦ hrj (Fin.ext h)
      simp [decide_eq_false hne, hrj]
  have hsurj : Function.Surjective M.mulVecLin := fun y ↦
    ⟨Inv *ᵥ y, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hMI, Matrix.one_mulVec]⟩
  have hinj : Function.Injective M.mulVecLin := LinearMap.injective_iff_surjective.mpr hsurj
  intro v hv
  let v₀ := v ⟨0, by omega⟩
  let v₁ := v ⟨Q, by omega⟩
  let w₀ : Fin 3 → ZMod 2 := ![v₀, v₁, v₀ + v₁]
  have hw₀ : w₀ 0 + w₀ 1 + w₀ 2 = 0 := by
    simp only [w₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) v₀ with h0 | h0 <;>
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) v₁ with h1 | h1 <;>
      rw [h0, h1] <;> decide
  let v' : Fin (3 * Q) → ZMod 2 := v - constBlockVec Q w₀
  have hv'ker : Hᵀ *ᵥ v' = 0 := by
    rw [Matrix.mulVec_sub, hv, constBlockVec_mem_ker_transpose B aF aFInv bF aG aGInv bG
      hspecQ hinvF hinvG isZ hw₀, sub_zero]
  have hv'0 : v' ⟨0, by omega⟩ = 0 := by
    have hdiv0 : (⟨0, by omega⟩ : Fin (3 * Q)).divNat = 0 := Fin.ext (Nat.zero_div Q)
    rw [show v' ⟨0, by omega⟩ = v ⟨0, by omega⟩ - constBlockVec Q w₀ ⟨0, by omega⟩ from rfl]
    rw [constBlockVec, hdiv0]
    simp [w₀, v₀]
  have hv'Q : v' ⟨Q, by omega⟩ = 0 := by
    have hdiv1 : (⟨Q, by omega⟩ : Fin (3 * Q)).divNat = 1 := Fin.ext (Nat.div_self hQ)
    simp [v', constBlockVec, hdiv1, w₀, v₁]
  have hMv' : M.mulVecLin (v' ∘ restCoord) = 0 := by
    ext r
    change (∑ c : Fin N, H (restCoord c) (colAt r) * v' (restCoord c)) = 0
    have hsum_all : (∑ idx : Fin (3 * Q), H idx (colAt r) * v' idx) = 0 :=
      congrFun hv'ker (colAt r)
    rw [← hsum_all]
    have hsplit : (∑ idx : Fin (3 * Q), H idx (colAt r) * v' idx) =
        ∑ idx : Fin (3 * Q),
          if ∃ c : Fin N, restCoord c = idx then H idx (colAt r) * v' idx else 0 := by
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      by_cases h : ∃ c : Fin N, restCoord c = idx
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte]
        have h0Q : idx = ⟨0, by omega⟩ ∨ idx = ⟨Q, by omega⟩ := by
          by_contra hnot
          push Not at hnot
          by_cases hlt : idx.val < Q
          · refine h ⟨⟨idx.val - 1, by omega⟩, Fin.ext ?_⟩
            dsimp only [restCoord, baseRestToIdx]
            have hne0 : idx.val ≠ 0 := fun hz ↦ hnot.1 (Fin.ext hz)
            simp only [show idx.val - 1 < Q - 1 by omega, ↓reduceIte]
            omega
          · refine h ⟨⟨idx.val - 2, by omega⟩, Fin.ext ?_⟩
            dsimp only [restCoord, baseRestToIdx]
            have hneQ : idx.val ≠ Q := fun hz ↦ hnot.2 (Fin.ext hz)
            simp only [show ¬ idx.val - 2 < Q - 1 by omega, ↓reduceIte]
            omega
        rcases h0Q with rfl | rfl
        · rw [hv'0, mul_zero]
        · rw [hv'Q, mul_zero]
    rw [hsplit, ← Finset.sum_filter]
    refine Finset.sum_bij (fun (c : Fin N) _ ↦ restCoord c)
      (fun c _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, rfl⟩)
      (fun _ _ _ _ h ↦ hrest_inj h)
      (fun idx hidx ↦ by
        obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hidx).2
        exact ⟨c, Finset.mem_univ _, hc⟩)
      (fun c _ ↦ rfl)
  have hv'rest : v' ∘ restCoord = 0 := hinj (by rw [hMv', map_zero])
  have hv'zero : v' = 0 := by
    ext idx
    by_cases h0 : idx = ⟨0, by omega⟩
    · subst h0; exact hv'0
    · by_cases hQ0 : idx = ⟨Q, by omega⟩
      · subst hQ0; exact hv'Q
      · obtain ⟨c, hc⟩ : ∃ c : Fin N, restCoord c = idx := by
          by_cases hlt : idx.val < Q
          · refine ⟨⟨idx.val - 1, by omega⟩, Fin.ext ?_⟩
            dsimp only [restCoord, baseRestToIdx]
            have hne0 : idx.val ≠ 0 := fun hz ↦ h0 (Fin.ext hz)
            simp only [show idx.val - 1 < Q - 1 by omega, ↓reduceIte]
            omega
          · refine ⟨⟨idx.val - 2, by omega⟩, Fin.ext ?_⟩
            dsimp only [restCoord, baseRestToIdx]
            have hneQ : idx.val ≠ Q := fun hz ↦ hQ0 (Fin.ext hz)
            simp only [show ¬ idx.val - 2 < Q - 1 by omega, ↓reduceIte]
            omega
        rw [← hc]
        exact congrFun hv'rest c
  exact ⟨w₀, hw₀, sub_eq_zero.mp hv'zero⟩

/-! ### Exact parity-check matrix rank and CSS logical dimension -/

/-- Exact binary rank `\mathrm{rank}(H) = 3 P - 2` when `H` has a `3`-block-constant transpose
kernel containing all zero-sum block-constant vectors. -/
theorem rank_eq_of_hasConstBlockKer {P : ℕ} [NeZero P] (A : AffineAPMFamily 6 P)
    (aF aFInv bF aG aGInv bG : Fin 6 → ℕ)
    (hspec : ∀ u : Fin 6, (A.aF (u.val : ZMod 6) : ZMod P).val = aF u ∧
      (A.bF (u.val : ZMod 6)).val = bF u ∧ (A.aG (u.val : ZMod 6) : ZMod P).val = aG u ∧
      (A.bG (u.val : ZMod 6)).val = bG u)
    (hF : ∀ u : Fin 6, (aF u : ZMod P) * aFInv u = 1)
    (hG : ∀ u : Fin 6, (aG u : ZMod P) * aGInv u = 1)
    (isZ : Bool)
    (hker : HasConstBlockKer (if isZ then
      (A.toAPMFamily.toCSSDecomposition 3 (by decide)).HZ
    else (A.toAPMFamily.toCSSDecomposition 3 (by decide)).HX)) :
    (if isZ then (A.toAPMFamily.toCSSDecomposition 3 (by decide)).HZ
      else (A.toAPMFamily.toCSSDecomposition 3 (by decide)).HX).rank = 3 * P - 2 := by
  have hP : 0 < P := NeZero.pos P
  let H := if isZ then (A.toAPMFamily.toCSSDecomposition 3 (by decide)).HZ
    else (A.toAPMFamily.toCSSDecomposition 3 (by decide)).HX
  have hspecP : ∀ u : Fin 6, (A.aF (u.val : ZMod 6) : ZMod P) = (aF u : ZMod P) ∧
      A.bF (u.val : ZMod 6) = (bF u : ZMod P) ∧
      (A.aG (u.val : ZMod 6) : ZMod P) = (aG u : ZMod P) ∧
      A.bG (u.val : ZMod 6) = (bG u : ZMod P) := fun u ↦ by
    have hs := hspec u
    exact ⟨by rw [← hs.1, ZMod.natCast_zmod_val], by rw [← hs.2.1, ZMod.natCast_zmod_val],
      by rw [← hs.2.2.1, ZMod.natCast_zmod_val], by rw [← hs.2.2.2, ZMod.natCast_zmod_val]⟩
  have hinvF : ∀ u : Fin 6, (aF u * aFInv u) % P = 1 % P := fun u ↦ by
    have h1 : ((aF u * aFInv u : ℕ) : ZMod P) = ((1 : ℕ) : ZMod P) := by
      simpa [Nat.cast_mul] using hF u
    have h2 := congrArg ZMod.val h1
    rwa [ZMod.val_natCast, ZMod.val_natCast] at h2
  have hinvG : ∀ u : Fin 6, (aG u * aGInv u) % P = 1 % P := fun u ↦ by
    have h1 : ((aG u * aGInv u : ℕ) : ZMod P) = ((1 : ℕ) : ZMod P) := by
      simpa [Nat.cast_mul] using hG u
    have h2 := congrArg ZMod.val h1
    rwa [ZMod.val_natCast, ZMod.val_natCast] at h2
  have hcb : ∀ (w : Fin 3 → ZMod 2) (i : Fin 3) (r : Fin P),
      constBlockVec P w (activeRowEquiv 3 P (i, r)) = w i := fun w i r ↦ by
    simp [constBlockVec, activeRowEquiv_apply, finProdFinEquiv_divNat]
  let e : (Fin 2 → ZMod 2) ≃ₗ[ZMod 2] LinearMap.ker Hᵀ.mulVecLin :=
    { toFun := fun u ↦ ⟨constBlockVec P ![u 0, u 1, u 0 + u 1], by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        exact constBlockVec_mem_ker_transpose A aF aFInv bF aG aGInv bG hspecP hinvF hinvG isZ
          (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
              generalize u 0 = x; generalize u 1 = y; decide +revert)⟩
      invFun := fun v j ↦ v.1 (activeRowEquiv 3 P (⟨j.val, by omega⟩, ⟨0, hP⟩))
      map_add' := fun u₁ u₂ ↦ Subtype.ext (by
        ext rIdx
        obtain ⟨⟨i, r⟩, rfl⟩ := (activeRowEquiv 3 P).surjective rIdx
        simp only [Pi.add_apply, Submodule.coe_add, hcb]
        fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one, add_add_add_comm])
      map_smul' := fun a u ↦ Subtype.ext (by
        ext rIdx
        obtain ⟨⟨i, r⟩, rfl⟩ := (activeRowEquiv 3 P).surjective rIdx
        simp only [Pi.smul_apply, SetLike.val_smul, RingHom.id_apply, smul_eq_mul, hcb]
        fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one, mul_add])
      left_inv := fun u ↦ by
        ext j
        fin_cases j
        · exact hcb ![u 0, u 1, u 0 + u 1] 0 ⟨0, hP⟩
        · exact hcb ![u 0, u 1, u 0 + u 1] 1 ⟨0, hP⟩
      right_inv := fun v ↦ Subtype.ext (by
        obtain ⟨w, hw0, hweq⟩ := hker v.1 (by
          rw [← Matrix.mulVecLin_apply]
          exact LinearMap.mem_ker.mp v.2)
        have hw2 : w 2 = w 0 + w 1 := by
          revert hw0
          generalize w 0 = a; generalize w 1 = b; generalize w 2 = c
          decide +revert
        ext rIdx
        obtain ⟨⟨i, r⟩, rfl⟩ := (activeRowEquiv 3 P).surjective rIdx
        change constBlockVec P ![v.1 (activeRowEquiv 3 P (0, ⟨0, hP⟩)),
            v.1 (activeRowEquiv 3 P (1, ⟨0, hP⟩)),
            v.1 (activeRowEquiv 3 P (0, ⟨0, hP⟩)) + v.1 (activeRowEquiv 3 P (1, ⟨0, hP⟩))]
            (activeRowEquiv 3 P (i, r)) = v.1 (activeRowEquiv 3 P (i, r))
        rw [hweq, hcb, hcb, hcb, hcb]
        fin_cases i
        · rfl
        · rfl
        · exact hw2.symm) }
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker Hᵀ.mulVecLin) = 2 := by
    rw [← LinearEquiv.finrank_eq e, Module.finrank_fin_fun]
  have hnull := LinearMap.finrank_range_add_finrank_ker Hᵀ.mulVecLin
  rw [hker_dim, Module.finrank_fin_fun] at hnull
  have hrT : Hᵀ.rank = Module.finrank (ZMod 2) (LinearMap.range Hᵀ.mulVecLin) := rfl
  rw [← Matrix.rank_transpose H, hrT]
  omega

/-- Dimension difference `\dim(C_X) - \dim(C_Z^\perp) = 6 P + 4` when both check matrices have
rank `3 P - 2`. -/
theorem css_finrank_codeX_sub_dual_eq {P : ℕ} [NeZero P]
    (C : CSSDecomposition (3 * P) ((6 - 3) * P) (3 * P) ((6 - 3) * P) (2 * 6 * P))
    (hrX : C.HX.rank = 3 * P - 2) (hrZ : C.HZ.rank = 3 * P - 2) :
    Module.finrank (ZMod 2) C.codeX -
      Module.finrank (ZMod 2) C.codeZ.euclideanDual = 6 * P + 4 := by
  have hP : 0 < P := NeZero.pos P
  have hcodeX_ker : C.codeX = LinearMap.ker C.HX.mulVecLin := by
    ext x
    rw [C.mem_codeX_iff, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  have hnull := LinearMap.finrank_range_add_finrank_ker C.HX.mulVecLin
  rw [← hcodeX_ker, Module.finrank_fin_fun] at hnull
  have hrHX : C.HX.rank = Module.finrank (ZMod 2) (LinearMap.range C.HX.mulVecLin) := rfl
  have hdimX : Module.finrank (ZMod 2) C.codeX = 2 * 6 * P - C.HX.rank := by omega
  have hdimZ : Module.finrank (ZMod 2) C.codeZ.euclideanDual = C.HZ.rank := by
    rw [C.codeZ_euclideanDual, Matrix.finrank_generatedBy]
  rw [hdimX, hdimZ, hrX, hrZ]
  omega

/-- CSS logical qubit quotient dimension `\dim(C_X / C_Z^\perp) = 6 P + 4` when
`H_X H_Z^{\mathsf T} = 0` and both check matrices have rank `3 P - 2`. -/
theorem css_finrank_logical_quotient_eq {P : ℕ} [NeZero P]
    (C : CSSDecomposition (3 * P) ((6 - 3) * P) (3 * P) ((6 - 3) * P) (2 * 6 * P))
    (horthog : C.HX * C.HZ.transpose = 0)
    (hrX : C.HX.rank = 3 * P - 2) (hrZ : C.HZ.rank = 3 * P - 2) :
    Module.finrank (ZMod 2) (C.codeX ⧸ C.codeZ.euclideanDual.comap C.codeX.subtype) =
      6 * P + 4 := by
  rw [Submodule.finrank_quotient]
  have hle : C.codeZ.euclideanDual ≤ C.codeX := C.codeZ_euclideanDual_le_codeX_iff.mpr horthog
  let f : ↥(C.codeZ.euclideanDual.comap C.codeX.subtype) →ₗ[ZMod 2] ↥C.codeZ.euclideanDual :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hbij : Function.Bijective f :=
    ⟨fun x y h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : ↥C.codeZ.euclideanDual ↦ z.1) h)),
      fun y ↦ ⟨⟨⟨y.1, hle y.2⟩, y.2⟩, rfl⟩⟩
  have hdim_eq : Module.finrank (ZMod 2) ↥(C.codeZ.euclideanDual.comap C.codeX.subtype) =
      Module.finrank (ZMod 2) ↥C.codeZ.euclideanDual :=
    (LinearEquiv.ofBijective f hbij).finrank_eq
  rw [hdim_eq]
  exact css_finrank_codeX_sub_dual_eq C hrX hrZ

end Papers.arxiv_2604_15307

end
