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

public import Papers.arxiv_2604_15307.PeriodicWitness

/-!
# Representative `P = 768` APM-LDPC Codes `C_{10}` and `C_9`

Formalization of the representative `(3, 12)` (`M = 6, P = 768, n = 9216`) affine-permutation-matrix
CSS codes `C_{10}` and `C_9` from Table 1, Section 7 (Examples 7.1 and 7.2), and Table 2 of Kenta
Kasai, *Heuristic Search for Minimum-Distance Upper-Bound Witnesses in Quantum APM-LDPC Codes*
(`arXiv:2604.15307v1`).

## Main declarations

* Code `C_{10}` (`P = 768, n = 9216`): `codeC10Family`, `codeC10Family_params`, `codeC10`,
  `codeC10_def`, `codeC10_orthog`, `c10AlphaOffsets`, `c10LatWitness`,
  `c10LatWitness_apply_offset`, `c10LatWitness_hammingWeight`, `codeC10_latent_upper`
  (`d_X^{(\mathrm{lat})} \le 48` and `d_X \le 48`), `c10ZLatOffsets`, `c10ZLatWitness`,
  `c10ZLatWitness_def`, `c10ZLatWitness_hammingWeight`, `codeC10_latent_Z_upper`
  (`d_Z^{(\mathrm{lat})} \le 48` and `d_Z \le 48`).
* Code `C_9` (`P = 768, n = 9216`): `codeC9Family`, `codeC9Family_params`, `codeC9`, `codeC9_def`,
  `codeC9_orthog`, `c9QuotSupport`, `codeC9_full_fiber_upper`
  (`d_X^{(\mathrm{nlat})} \le 32` and `d_X \le 32`), `c9LatWitness`, `c9LatWitness_hammingWeight`,
  `codeC9_latent_upper` (`d_X^{(\mathrm{lat})} \le 48` and `d_X \le 48`), `c9ZLatOffsets`,
  `c9ZLatWitness`, `c9ZLatWitness_def`, `c9ZLatWitness_hammingWeight`, `codeC9_latent_Z_upper`
  (`d_Z^{(\mathrm{lat})} \le 48` and `d_Z \le 48`).

## Source correspondence

* Table 1 (`\label{tab:p768-apm-en}`, `ub_en.tex` lines 1363--1372): affine tables for `C_9` and
  `C_{10}`.
* Section 7, Example (`d_X^{(\mathrm{lat})} = 48` and `Z`-side transpose search
  `d_Z^{(\mathrm{lat})} \le 48` for `C_{10}`, `ub_en.tex` lines 1382--1435) and Table 2
  (`ub_en.tex` line 1740): `c10AlphaOffsets`, `c10LatWitness`, `c10LatWitness_apply_offset`,
  `c10LatWitness_hammingWeight`, `codeC10_latent_upper`, `c10ZLatOffsets`, `c10ZLatWitness`,
  `c10ZLatWitness_hammingWeight`, `codeC10_latent_Z_upper`.
* Section 7, Example (`d_X^{(\mathrm{blk})} = 32` for `C_9`, `ub_en.tex` lines 1437--1479):
  `c9QuotSupport`, `codeC9_full_fiber_upper`.
* Appendix A, Example (`d_X^{(\mathrm{lat})} = 48` and `d_Z^{(\mathrm{lat})} = 48` upper bounds
  for `C_9`, `ub_en.tex` lines 1938--1955) and Table 2 (`ub_en.tex` line 1737): `c9LatWitness`,
  `c9LatWitness_hammingWeight`, `codeC9_latent_upper`, `c9ZLatOffsets`, `c9ZLatWitness`,
  `c9ZLatWitness_hammingWeight`, `codeC9_latent_Z_upper`.

## Formalization Notes

* The heading of the `C_9` full-fiber example in `ub_en.tex` line 1437 prints `for C_1`, while the
  body (line 1438) and Table 2 (line 1736) treat `C_9` (`P = 768`); all formalizations here
  verify `codeC9`.
-/

public section

namespace Papers.arxiv_2604_15307

open Matrix Finset

/-! ### Fast kernel-friendly bit-mask and CSS-commutation helpers -/

private def checkRange (n : ℕ) (p : ℕ → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => p k && checkRange k p

private lemma checkRange_eq_true {n : ℕ} {p : ℕ → Bool} (h : checkRange n p = true) :
    ∀ k, k < n → p k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    simp only [checkRange, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih h.2 k hlt
    · exact h.1

private def evalCommNe3 (P : ℕ) (aF bF aG bG : Fin 6 → ℕ) : Bool :=
  [0, 1, 2, 4, 5].all fun r ↦
    (List.finRange 6).all fun u ↦
      let rf : Fin 6 := ⟨(r + 6 - u.val) % 6, Nat.mod_lt _ (by decide)⟩
      ((aF u % P) * (bG rf % P) + bF u % P) % P ==
        ((aG rf % P) * (bF u % P) + bG rf % P) % P

private lemma comm_ne3_of_nat {P : ℕ} [NeZero P]
    (A : AffineAPMFamily 6 P) (aF bF aG bG : Fin 6 → ℕ)
    (hspec : ∀ u : Fin 6, (A.aF (u.val : ZMod 6) : ZMod P).val = aF u ∧
      (A.bF (u.val : ZMod 6)).val = bF u ∧ (A.aG (u.val : ZMod 6) : ZMod P).val = aG u ∧
      (A.bG (u.val : ZMod 6)).val = bG u)
    (h : evalCommNe3 P aF bF aG bG = true) :
    ∀ r : ZMod 6, r ≠ 3 → ∀ u : ZMod 6,
      (A.aF u : ZMod P) * A.bG (r - u) + A.bF u = (A.aG (r - u) : ZMod P) * A.bF u + A.bG (r - u) :=
  fun r hr u ↦ by
  let rf : Fin 6 := ⟨r.val, ZMod.val_lt r⟩
  let uf : Fin 6 := ⟨u.val, ZMod.val_lt u⟩
  have hrmem : rf.val ∈ [0, 1, 2, 4, 5] := by
    have hlt := rf.isLt
    have hne3 : rf.val ≠ 3 :=
      fun h3 ↦ hr (by rw [← ZMod.natCast_zmod_val r, show r.val = 3 from h3]; rfl)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  let dif : Fin 6 := ⟨(rf.val + 6 - uf.val) % 6, Nat.mod_lt _ (by decide)⟩
  have hr_eq : r = (rf.val : ZMod 6) := (ZMod.natCast_zmod_val r).symm
  have hu_eq : u = (uf.val : ZMod 6) := (ZMod.natCast_zmod_val u).symm
  have hsub : r - u = (dif.val : ZMod 6) := by
    apply (ZMod.val_injective 6).eq_iff.mp
    rw [hr_eq, hu_eq, zmod6_sub_nat rf.val uf.val rf.isLt uf.isLt, ZMod.val_natCast,
      Nat.mod_eq_of_lt dif.isLt]
  rw [hsub, hu_eq, ← (ZMod.natCast_zmod_val (A.aF (uf.val : ZMod 6) : ZMod P)),
    ← (ZMod.natCast_zmod_val (A.bF (uf.val : ZMod 6))),
    ← (ZMod.natCast_zmod_val (A.aG (dif.val : ZMod 6) : ZMod P)),
    ← (ZMod.natCast_zmod_val (A.bG (dif.val : ZMod 6))),
    (hspec uf).1, (hspec uf).2.1, (hspec dif).2.2.1, (hspec dif).2.2.2]
  apply (ZMod.val_injective P).eq_iff.mp
  have hb := List.all_eq_true.mp (List.all_eq_true.mp h rf.val hrmem) uf (List.mem_finRange uf)
  simpa [dif, ZMod.val_add, ZMod.val_mul, ZMod.val_natCast, Nat.add_mod, Nat.mul_mod] using
    eq_of_beq hb

private lemma orthog_six_three_of_nat {P : ℕ} [NeZero P]
    (A : AffineAPMFamily 6 P) (aF bF aG bG : Fin 6 → ℕ)
    (hspec : ∀ u : Fin 6, (A.aF (u.val : ZMod 6) : ZMod P).val = aF u ∧
      (A.bF (u.val : ZMod 6)).val = bF u ∧ (A.aG (u.val : ZMod 6) : ZMod P).val = aG u ∧
      (A.bG (u.val : ZMod 6)).val = bG u)
    (h : evalCommNe3 P aF bF aG bG = true) :
    (A.toAPMFamily.toCSSDecomposition 3 (by decide)).HX *
      (A.toAPMFamily.toCSSDecomposition 3 (by decide)).HZ.transpose = 0 :=
  affineAPMFamily_six_three_orthog A (comm_ne3_of_nat A aF bF aG bG hspec h)

private def maskBlock (m₀ m₁ m₂ m₃ : ℕ) (b : Fin (2 * 6)) : ℕ :=
  match b.val with | 0 => m₀ | 1 => m₁ | 2 => m₂ | 3 => m₃ | _ => 0

private def bitZ2 (m k : ℕ) : ZMod 2 := if (m / 2 ^ k % 2 == 1) then 1 else 0

private lemma ite_bitZ2_add (p q r s : Bool) :
    ((if p then (1 : ZMod 2) else 0) + (if q then 1 else 0) +
      (if r then 1 else 0) + (if s then 1 else 0) = 0) ↔
    !(xor (xor p q) (xor r s)) = true := by
  cases p <;> cases q <;> cases r <;> cases s <;> decide

private def maskVec4 (m₀ m₁ m₂ m₃ : ℕ) (idx : Fin (2 * 6 * 256)) : ZMod 2 :=
  let bc := (finProdFinEquiv (m := 2 * 6) (n := 256)).symm idx
  bitZ2 (maskBlock m₀ m₁ m₂ m₃ bc.1) bc.2.val

private lemma maskVec4_finProdFinEquiv (m₀ m₁ m₂ m₃ : ℕ) (b : Fin (2 * 6)) (c : Fin 256) :
    maskVec4 m₀ m₁ m₂ m₃ (finProdFinEquiv (b, c)) =
      bitZ2 (maskBlock m₀ m₁ m₂ m₃ b) c.val := by
  simp only [maskVec4, Equiv.symm_apply_apply]

private def evalHXMask4 (ABar : AffineAPMFamily 6 256) (m₀ m₁ m₂ m₃ : ℕ)
    (k : Fin 6) (r : Fin 256) : ZMod 2 :=
  bitZ2 m₀ (evalAff ABar true (((0 : Fin 6).val : ZMod 6) - (k.val : ZMod 6)) r).val +
  bitZ2 m₁ (evalAff ABar true (((1 : Fin 6).val : ZMod 6) - (k.val : ZMod 6)) r).val +
  bitZ2 m₂ (evalAff ABar true (((2 : Fin 6).val : ZMod 6) - (k.val : ZMod 6)) r).val +
  bitZ2 m₃ (evalAff ABar true (((3 : Fin 6).val : ZMod 6) - (k.val : ZMod 6)) r).val

private lemma colEquiv_eq_prod (M P : ℕ) (b : Fin 2) (j : Fin M) (c : Fin P) :
    colEquiv M P (b, j, c) = finProdFinEquiv (finProdFinEquiv (b, j), c) := by
  fin_cases b <;> { ext; simp [colEquiv_zero, colEquiv_one]; ring }

private lemma hx6_mulVec_maskVec4_apply (ABar : AffineAPMFamily 6 256)
    (m₀ m₁ m₂ m₃ : ℕ) (k : Fin 6) (r : Fin 256) :
    ((ABar.toAPMFamily.toCSSDecomposition 6 (le_refl 6)).HX *ᵥ maskVec4 m₀ m₁ m₂ m₃)
      (activeRowEquiv 6 256 (k, r)) = evalHXMask4 ABar m₀ m₁ m₂ m₃ k r := by
  have hsum : ((ABar.toAPMFamily.toCSSDecomposition 6 (le_refl 6)).HX *ᵥ
      maskVec4 m₀ m₁ m₂ m₃) (activeRowEquiv 6 256 (k, r)) =
      ∑ col : Fin 2 × Fin 6 × Fin 256, ABar.toAPMFamily.HXBlock 6 (le_refl 6) (k, r) col *
        maskVec4 m₀ m₁ m₂ m₃ (colEquiv 6 256 col) := by
    simp only [APMFamily.toCSSDecomposition_HX, Matrix.mulVec, dotProduct,
      Matrix.submatrix_apply, Equiv.symm_apply_apply]
    exact Fintype.sum_equiv (colEquiv 6 256).symm _ _ fun col ↦ by rw [Equiv.apply_symm_apply]
  rw [hsum]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, colEquiv_eq_prod, maskVec4_finProdFinEquiv]
  have hb1 : ∀ j : Fin 6, ∀ c : Fin 256, ABar.toAPMFamily.HXBlock 6 (le_refl 6) (k, r) (1, j, c) *
      bitZ2 (maskBlock m₀ m₁ m₂ m₃ (finProdFinEquiv (1, j))) c.val = 0 := fun j c ↦ by
    have hm : maskBlock m₀ m₁ m₂ m₃ (finProdFinEquiv (1, j)) = 0 := by fin_cases j <;> rfl
    simp [hm, bitZ2]
  have hb0 : ∀ j : Fin 6,
      (∑ c : Fin 256, ABar.toAPMFamily.HXBlock 6 (le_refl 6) (k, r) (0, j, c) *
        bitZ2 (maskBlock m₀ m₁ m₂ m₃ (finProdFinEquiv (0, j))) c.val) =
      bitZ2 (maskBlock m₀ m₁ m₂ m₃ (finProdFinEquiv (0, j)))
        (evalAff ABar true ((j.val : ZMod 6) - (k.val : ZMod 6)) r).val := fun j ↦ by
    have hev := by
      simpa only [↓reduceIte] using
        affinePerm_eq_evalAff ABar true ((j.val : ZMod 6) - (k.val : ZMod 6)) r
    simp only [APMFamily.HXBlock_apply, APMFamily.HXHatBlock_zero, Fin.val_castLE,
      permMatrix_eq_ite, hev, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte]
  simp only [hb1, Finset.sum_const_zero, add_zero, hb0, Fin.sum_univ_six]
  change bitZ2 m₀ _ + bitZ2 m₁ _ + bitZ2 m₂ _ + bitZ2 m₃ _ + bitZ2 0 _ + bitZ2 0 _ = _
  simp only [bitZ2, Nat.zero_div, Nat.zero_mod, show ((0 : ℕ) == 1) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, add_zero]
  rfl

private def evalNatHXMask4Bool (aF bF : Fin 6 → ℕ) (m₀ m₁ m₂ m₃ k r : ℕ) : Bool :=
  let evalB (j : ℕ) : ℕ :=
    let uf : Fin 6 := ⟨(j + 6 - k % 6) % 6, Nat.mod_lt _ (by decide)⟩
    (aF uf * r + bF uf) % 256
  !(xor (xor (m₀ / 2 ^ evalB 0 % 2 == 1) (m₁ / 2 ^ evalB 1 % 2 == 1))
        (xor (m₂ / 2 ^ evalB 2 % 2 == 1) (m₃ / 2 ^ evalB 3 % 2 == 1)))

private def checkNatHXMask4 (aF bF : Fin 6 → ℕ) (m₀ m₁ m₂ m₃ : ℕ) (isLat : Bool) : Bool :=
  let base := if isLat then 3 else 0
  checkRange 3 fun i ↦ checkRange 16 fun a ↦ checkRange 16 fun b ↦
    evalNatHXMask4Bool aF bF m₀ m₁ m₂ m₃ (base + i) (16 * a + b)

private lemma hx_or_hxLat_lift_maskVec4_eq_zero (A : AffineAPMFamily 6 768)
    (aF bF aG bG : Fin 6 → ℕ)
    (hspec : ∀ u : Fin 6, (A.aF (u.val : ZMod 6) : ZMod 768).val = aF u ∧
      (A.bF (u.val : ZMod 6)).val = bF u ∧ (A.aG (u.val : ZMod 6) : ZMod 768).val = aG u ∧
      (A.bG (u.val : ZMod 6)).val = bG u) (m₀ m₁ m₂ m₃ : ℕ) (isLat : Bool)
    (hcheck : checkNatHXMask4 aF bF m₀ m₁ m₂ m₃ isLat = true) :
    (let C := A.toAPMFamily.toCSSDecomposition 3 (by decide)
      if isLat then C.HXLat else C.HX) *ᵥ
        multiBlockLift (2 * 6) (m := 3) (Q := 256) rfl (maskVec4 m₀ m₁ m₂ m₃) = 0 := by
  have hev : ∀ (j k : Fin 6) (r : Fin 256),
      (evalAff (A.quotient 3 256 rfl) true ((j.val : ZMod 6) - (k.val : ZMod 6)) r).val =
      let uf : Fin 6 := ⟨(j.val + 6 - k.val % 6) % 6, Nat.mod_lt _ (by decide)⟩
      (aF uf * r.val + bF uf) % 256 := fun j k r ↦ by
    let u : ZMod 6 := (j.val : ZMod 6) - (k.val : ZMod 6)
    have huf : (⟨u.val, ZMod.val_lt u⟩ : Fin 6) =
        ⟨(j.val + 6 - k.val % 6) % 6, Nat.mod_lt _ (by decide)⟩ :=
      Fin.ext (by rw [Nat.mod_eq_of_lt k.isLt]; exact zmod6_sub_nat j.val k.val j.isLt k.isLt)
    simpa [huf] using evalAff_quot_val A (m := 3) (Q := 256) rfl aF bF aG bG hspec true u r
  have hrow6 : ∀ (i : Fin 3) (k : Fin 6)
      (hkval : k.val = (if isLat then 3 else 0) + i.val) (p : Fin 768),
      ((A.toAPMFamily.toCSSDecomposition 6 (le_refl 6)).HX *ᵥ
        multiBlockLift (2 * 6) (m := 3) (Q := 256) rfl (maskVec4 m₀ m₁ m₂ m₃))
          (activeRowEquiv 6 768 (k, p)) = 0 := fun i k hkval p ↦ by
    rw [A.toAPMFamily.HX_mulVec_multiBlockLift (A.quotient 3 256 rfl).toAPMFamily
      6 (le_refl 6) (m := 3) rfl (fun u ↦ ⟨A.aF u, A.bF u, (A.aF u).isUnit, by simp, by simp⟩)
      (fun u ↦ ⟨A.aG u, A.bG u, (A.aG u).isUnit, by simp, by simp⟩),
      activeRowEquiv_apply, multiBlockLift_finProdFinEquiv]
    have hslice : (fun r : Fin 256 ↦
        (((A.quotient 3 256 rfl).toAPMFamily.toCSSDecomposition 6 (le_refl 6)).HX *ᵥ
          maskVec4 m₀ m₁ m₂ m₃) (finProdFinEquiv (k, r))) = 0 := by
      ext ⟨v, hv⟩
      rw [← activeRowEquiv_apply, hx6_mulVec_maskVec4_apply, Pi.zero_apply]
      have hchk := checkRange_eq_true
        (checkRange_eq_true (checkRange_eq_true hcheck i.val i.isLt) (v / 16) (by omega))
        (v % 16) (Nat.mod_lt v (by decide))
      rw [Nat.div_add_mod] at hchk
      simp only [evalHXMask4, bitZ2]
      rw [hev 0 k ⟨v, hv⟩, hev 1 k ⟨v, hv⟩, hev 2 k ⟨v, hv⟩, hev 3 k ⟨v, hv⟩, hkval]
      rw [ite_bitZ2_add]
      simpa [evalNatHXMask4Bool] using hchk
    rw [hslice, map_zero, Pi.zero_apply]
  dsimp only
  cases isLat
  · ext row
    obtain ⟨⟨i, p⟩, rfl⟩ := (activeRowEquiv 3 768).surjective row
    have hr := hrow6 i (Fin.castLE (by decide : 3 ≤ 6) i) (by simp) p
    simp only [Bool.false_eq_true, ↓reduceIte, Pi.zero_apply]
    rw [← hr, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun col _ ↦ congrArg (· * _) ?_
    rw [APMFamily.toCSSDecomposition_HX, APMFamily.toCSSDecomposition_HX, Matrix.submatrix_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      APMFamily.HXBlock_apply, APMFamily.HXBlock_apply, Fin.castLE_refl]
  · ext row
    obtain ⟨⟨l, p⟩, rfl⟩ := (latentRowEquiv 6 3 768).surjective row
    let k : Fin 6 := Fin.cast (Nat.add_sub_of_le (by decide : 3 ≤ 6)) (Fin.natAdd 3 l)
    have hr := hrow6 l k (by simp [k, Nat.add_comm]) p
    simp only [↓reduceIte, Pi.zero_apply]
    rw [← hr, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun col _ ↦ congrArg (· * _) ?_
    rw [APMFamily.toCSSDecomposition_HXLat, APMFamily.toCSSDecomposition_HX, Matrix.submatrix_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      APMFamily.HXLatBlock_apply, APMFamily.HXBlock_apply, Fin.castLE_refl]

private lemma lift_maskVec4_finProdFinEquiv (m₀ m₁ m₂ m₃ : ℕ) (b : Fin (2 * 6)) (p : Fin 768) :
    multiBlockLift (2 * 6) (m := 3) (Q := 256) rfl (maskVec4 m₀ m₁ m₂ m₃)
      (finProdFinEquiv (b, p)) =
      bitZ2 (maskBlock m₀ m₁ m₂ m₃ b) (p.val % 256) := by
  rw [multiBlockLift_finProdFinEquiv, blockLift_apply, blockIndexEquiv_symm_apply,
    maskVec4_finProdFinEquiv]
  rfl

private def evalPeriodicDot768 (offsets : Fin 12 → Fin 192) (m₀ m₁ m₂ m₃ : ℕ) : ZMod 2 :=
  ∑ bq : Fin 12 × Fin 4,
    bitZ2 (maskBlock m₀ m₁ m₂ m₃ bq.1) (((offsets bq.1).val + 192 * bq.2.val) % 256)

private lemma dotProduct_periodic768_lift_maskVec4 (offsets : Fin 12 → Fin 192)
    (m₀ m₁ m₂ m₃ : ℕ) :
    dotProduct (indicatorVec (periodicBlockSupport 4 192 rfl offsets))
      (multiBlockLift (2 * 6) (m := 3) (Q := 256) rfl (maskVec4 m₀ m₁ m₂ m₃)) =
      evalPeriodicDot768 offsets m₀ m₁ m₂ m₃ := by
  rw [dotProduct_indicatorVec_left, periodicBlockSupport_def, Finset.sum_image (by
    intro ⟨k₁, q₁⟩ _ ⟨k₂, q₂⟩ _ h
    obtain ⟨rfl, hp⟩ := Prod.mk.inj (finProdFinEquiv.injective h)
    exact Prod.ext rfl (Prod.mk.inj ((blockIndexEquiv (m := 4) (Q := 192) rfl).injective hp)).2)]
  refine Finset.sum_congr rfl fun ⟨b, q⟩ _ ↦ ?_
  rw [lift_maskVec4_finProdFinEquiv, blockIndexEquiv_apply]

private lemma dotProduct_lift192_lift_maskVec4
    (l : List (Fin (2 * 6 * 192))) (hnodup : l.Nodup) (m₀ m₁ m₂ m₃ : ℕ) :
    dotProduct
      (multiBlockLift (2 * 6) (m := 4) (Q := 192) rfl (indicatorVec l.toFinset))
      (multiBlockLift (2 * 6) (m := 3) (Q := 256) rfl (maskVec4 m₀ m₁ m₂ m₃)) =
      (l.map fun idx ↦ ∑ q : Fin 4,
        bitZ2 (maskBlock m₀ m₁ m₂ m₃ idx.divNat) ((idx.modNat.val + 192 * q.val) % 256)).sum := by
  rw [dotProduct_multiBlockLift_left, dotProduct_list_toFinset hnodup]
  refine congrArg List.sum (List.map_congr_left fun idx _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_)
  rw [show ((finProdFinEquiv (m := 2 * 6) (n := 192)).symm idx).1 = idx.divNat from rfl,
      show ((finProdFinEquiv (m := 2 * 6) (n := 192)).symm idx).2 = idx.modNat from rfl,
      lift_maskVec4_finProdFinEquiv, blockIndexEquiv_apply]

private def evalHZMask4 (ABar : AffineAPMFamily 6 256) (m₀ m₁ m₂ m₃ : ℕ)
    (k : Fin 3) (r : Fin 256) : ZMod 2 :=
  bitZ2 m₀ (evalAffInv ABar false ((k.val : ZMod 6) - ((0 : Fin 4).val : ZMod 6)) r).val +
  bitZ2 m₁ (evalAffInv ABar false ((k.val : ZMod 6) - ((1 : Fin 4).val : ZMod 6)) r).val +
  bitZ2 m₂ (evalAffInv ABar false ((k.val : ZMod 6) - ((2 : Fin 4).val : ZMod 6)) r).val +
  bitZ2 m₃ (evalAffInv ABar false ((k.val : ZMod 6) - ((3 : Fin 4).val : ZMod 6)) r).val

private lemma hz3_mulVec_maskVec4_apply (ABar : AffineAPMFamily 6 256)
    (m₀ m₁ m₂ m₃ : ℕ) (k : Fin 3) (r : Fin 256) :
    ((ABar.toAPMFamily.toCSSDecomposition 3 (by decide)).HZ *ᵥ maskVec4 m₀ m₁ m₂ m₃)
      (activeRowEquiv 3 256 (k, r)) = evalHZMask4 ABar m₀ m₁ m₂ m₃ k r := by
  have hsum : ((ABar.toAPMFamily.toCSSDecomposition 3 (by decide)).HZ *ᵥ
      maskVec4 m₀ m₁ m₂ m₃) (activeRowEquiv 3 256 (k, r)) =
      ∑ col : Fin 2 × Fin 6 × Fin 256, ABar.toAPMFamily.HZBlock 3 (by decide) (k, r) col *
        maskVec4 m₀ m₁ m₂ m₃ (colEquiv 6 256 col) := by
    simp only [APMFamily.toCSSDecomposition_HZ, Matrix.mulVec, dotProduct,
      Matrix.submatrix_apply, Equiv.symm_apply_apply]
    exact Fintype.sum_equiv (colEquiv 6 256).symm _ _ fun col ↦ by rw [Equiv.apply_symm_apply]
  rw [hsum]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, colEquiv_eq_prod, maskVec4_finProdFinEquiv]
  have hb1 : ∀ j : Fin 6, ∀ c : Fin 256, ABar.toAPMFamily.HZBlock 3 (by decide) (k, r) (1, j, c) *
      bitZ2 (maskBlock m₀ m₁ m₂ m₃ (finProdFinEquiv (1, j))) c.val = 0 := fun j c ↦ by
    have hm : maskBlock m₀ m₁ m₂ m₃ (finProdFinEquiv (1, j)) = 0 := by fin_cases j <;> rfl
    simp [hm, bitZ2]
  have hb0 : ∀ j : Fin 6,
      (∑ c : Fin 256, ABar.toAPMFamily.HZBlock 3 (by decide) (k, r) (0, j, c) *
        bitZ2 (maskBlock m₀ m₁ m₂ m₃ (finProdFinEquiv (0, j))) c.val) =
      bitZ2 (maskBlock m₀ m₁ m₂ m₃ (finProdFinEquiv (0, j)))
        (evalAffInv ABar false ((k.val : ZMod 6) - (j.val : ZMod 6)) r).val := fun j ↦ by
    have hinv := by
      simpa only [Bool.false_eq_true, ↓reduceIte] using
        affinePerm_inv_eq_evalAffInv ABar false ((k.val : ZMod 6) - (j.val : ZMod 6)) r
    have hev : ∀ c : Fin 256,
        ABar.toAPMFamily.G ((k.val : ZMod 6) - (j.val : ZMod 6)) c = r ↔
          evalAffInv ABar false ((k.val : ZMod 6) - (j.val : ZMod 6)) r = c := fun c ↦ by
      rw [← hinv]
      exact ⟨fun h ↦ (Equiv.symm_apply_eq _).mpr h.symm,
        fun h ↦ ((Equiv.symm_apply_eq _).mp h).symm⟩
    simp only [APMFamily.HZBlock_apply, APMFamily.HZHatBlock_zero, Fin.val_castLE,
      Matrix.transpose_apply, permMatrix_eq_ite]
    have hcongr : (∑ c : Fin 256,
        (if ABar.toAPMFamily.G ((k.val : ZMod 6) - (j.val : ZMod 6)) c = r then (1 : ZMod 2)
          else 0) * bitZ2 (maskBlock m₀ m₁ m₂ m₃ (finProdFinEquiv (0, j))) c.val) =
        ∑ c : Fin 256,
          (if evalAffInv ABar false ((k.val : ZMod 6) - (j.val : ZMod 6)) r = c then (1 : ZMod 2)
            else 0) * bitZ2 (maskBlock m₀ m₁ m₂ m₃ (finProdFinEquiv (0, j))) c.val :=
      Finset.sum_congr rfl fun c _ ↦ congrArg (· * _) (if_congr (hev c) rfl rfl)
    rw [hcongr]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte]
  simp only [hb1, Finset.sum_const_zero, add_zero, hb0, Fin.sum_univ_six]
  change bitZ2 m₀ _ + bitZ2 m₁ _ + bitZ2 m₂ _ + bitZ2 m₃ _ + bitZ2 0 _ + bitZ2 0 _ = _
  simp only [bitZ2, Nat.zero_div, Nat.zero_mod, show ((0 : ℕ) == 1) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, add_zero]
  rfl

private def evalNatHZMask4Bool (aGInv bG : Fin 6 → ℕ) (m₀ m₁ m₂ m₃ k r : ℕ) : Bool :=
  let evalB (j : ℕ) : ℕ :=
    let uf : Fin 6 := ⟨(k + 6 - j) % 6, Nat.mod_lt _ (by decide)⟩
    (aGInv uf * (r + 256 - bG uf % 256)) % 256
  !(xor (xor (m₀ / 2 ^ evalB 0 % 2 == 1) (m₁ / 2 ^ evalB 1 % 2 == 1))
        (xor (m₂ / 2 ^ evalB 2 % 2 == 1) (m₃ / 2 ^ evalB 3 % 2 == 1)))

private def checkNatHZMask4 (aGInv bG : Fin 6 → ℕ) (m₀ m₁ m₂ m₃ : ℕ) : Bool :=
  checkRange 3 fun i ↦ checkRange 16 fun a ↦ checkRange 16 fun b ↦
    evalNatHZMask4Bool aGInv bG m₀ m₁ m₂ m₃ i (16 * a + b)

private lemma hz_lift_maskVec4_eq_zero (A : AffineAPMFamily 6 768)
    (aF bF aG bG aGInv : Fin 6 → ℕ)
    (hspec : ∀ u : Fin 6, (A.aF (u.val : ZMod 6) : ZMod 768).val = aF u ∧
      (A.bF (u.val : ZMod 6)).val = bF u ∧ (A.aG (u.val : ZMod 6) : ZMod 768).val = aG u ∧
      (A.bG (u.val : ZMod 6)).val = bG u)
    (hinvG : ∀ u : Fin 6, (aG u * aGInv u) % 256 = 1 % 256)
    (m₀ m₁ m₂ m₃ : ℕ) (hcheck : checkNatHZMask4 aGInv bG m₀ m₁ m₂ m₃ = true) :
    (A.toAPMFamily.toCSSDecomposition 3 (by decide)).HZ *ᵥ
      multiBlockLift (2 * 6) (m := 3) (Q := 256) rfl (maskVec4 m₀ m₁ m₂ m₃) = 0 := by
  have hev : ∀ (i : Fin 3) (j : Fin 4) (r : Fin 256),
      (evalAffInv (A.quotient 3 256 rfl) false ((i.val : ZMod 6) - (j.val : ZMod 6)) r).val =
      let uf : Fin 6 := ⟨(i.val + 6 - j.val) % 6, Nat.mod_lt _ (by decide)⟩
      (aGInv uf * (r.val + 256 - bG uf % 256)) % 256 := fun i j r ↦ by
    let u : ZMod 6 := (i.val : ZMod 6) - (j.val : ZMod 6)
    let uf : Fin 6 := ⟨(i.val + 6 - j.val) % 6, Nat.mod_lt _ (by decide)⟩
    have huf : (⟨u.val, ZMod.val_lt u⟩ : Fin 6) = uf := Fin.ext (by
      change u.val = _
      exact zmod6_sub_nat i.val j.val (by omega) (by omega))
    have hu : u = (uf.val : ZMod 6) := by rw [← huf, ZMod.natCast_zmod_val]
    change (evalAffInv (A.quotient 3 256 rfl) false u r).val = _
    exact zmod_inv_neg_mul_add_val ((A.quotient 3 256 rfl).aG u) ((A.quotient 3 256 rfl).bG u)
      (aG uf) (aGInv uf) (bG uf) (hinvG uf)
      (by rw [AffineAPMFamily.quotient_aG, zmod_cast_eq_natCast (m := 3) (Q := 256) rfl, hu,
        (hspec uf).2.2.1])
      (by rw [AffineAPMFamily.quotient_bG, zmod_cast_eq_natCast (m := 3) (Q := 256) rfl, hu,
        (hspec uf).2.2.2]) r
  rw [A.toAPMFamily.HZ_mulVec_multiBlockLift (A.quotient 3 256 rfl).toAPMFamily
    3 (by decide) rfl (fun u ↦ ⟨A.aF u, A.bF u, (A.aF u).isUnit, by simp, by simp⟩)
    (fun u ↦ ⟨A.aG u, A.bG u, (A.aG u).isUnit, by simp, by simp⟩)]
  have hslice : ((A.quotient 3 256 rfl).toAPMFamily.toCSSDecomposition 3 (by decide)).HZ *ᵥ
      maskVec4 m₀ m₁ m₂ m₃ = 0 := by
    ext row
    obtain ⟨⟨i, r⟩, rfl⟩ := (activeRowEquiv 3 256).surjective row
    rw [hz3_mulVec_maskVec4_apply, Pi.zero_apply]
    have hchk := checkRange_eq_true
      (checkRange_eq_true (checkRange_eq_true hcheck i.val i.isLt) (r.val / 16) (by omega))
      (r.val % 16) (Nat.mod_lt r.val (by decide))
    rw [Nat.div_add_mod] at hchk
    simp only [evalHZMask4, bitZ2]
    rw [hev i 0 r, hev i 1 r, hev i 2 r, hev i 3 r]
    rw [ite_bitZ2_add]
    simpa [evalNatHZMask4Bool] using hchk
  rw [hslice, map_zero]

private lemma hzLatOffsets_quot0_val (A : AffineAPMFamily 6 768)
    (aF bF aG bG aFInv aGInv : Fin 6 → ℕ)
    (hspec : ∀ u : Fin 6, (A.aF (u.val : ZMod 6) : ZMod 768).val = aF u ∧
      (A.bF (u.val : ZMod 6)).val = bF u ∧ (A.aG (u.val : ZMod 6) : ZMod 768).val = aG u ∧
      (A.bG (u.val : ZMod 6)).val = bG u)
    (hinvF : ∀ u : Fin 6, (aF u * aFInv u) % 192 = 1 % 192)
    (hinvG : ∀ u : Fin 6, (aG u * aGInv u) % 192 = 1 % 192) (k : Fin 12) :
    (hzLatOffsets (A.quotient 4 192 rfl) 0 0 k).val =
      let uf : Fin 6 := ⟨(3 + 6 - k.val % 6) % 6, Nat.mod_lt _ (by decide)⟩
      if k.val / 6 = 0 then (aGInv uf * (192 - bG uf % 192)) % 192
      else (aFInv uf * (192 - bF uf % 192)) % 192 := by
  let u : ZMod 6 := ((3 : ZMod 6) + ((0 : Fin 3).val : ZMod 6)) - ((k.val % 6 : ℕ) : ZMod 6)
  let uf : Fin 6 := ⟨(3 + 6 - k.val % 6) % 6, Nat.mod_lt _ (by decide)⟩
  have huf : (⟨u.val, ZMod.val_lt u⟩ : Fin 6) = uf := Fin.ext (by
    change u.val = _
    rw [show u = ((3 : ℕ) : ZMod 6) - ((k.val % 6 : ℕ) : ZMod 6) from rfl,
      zmod6_sub_nat 3 (k.val % 6) (by decide) (Nat.mod_lt _ (by decide))])
  have hu : u = (uf.val : ZMod 6) := by rw [← huf, ZMod.natCast_zmod_val]
  rw [hzLatOffsets_apply]
  change (evalAffInv (A.quotient 4 192 rfl) (decide (k.val / 6 ≠ 0)) u 0).val = _
  by_cases h : k.val / 6 = 0
  · have hz := zmod_inv_neg_mul_add_val ((A.quotient 4 192 rfl).aG u)
      ((A.quotient 4 192 rfl).bG u) (aG uf) (aGInv uf) (bG uf) (hinvG uf)
      (by rw [AffineAPMFamily.quotient_aG, zmod_cast_eq_natCast (m := 4) (Q := 192) rfl, hu,
        (hspec uf).2.2.1])
      (by rw [AffineAPMFamily.quotient_bG, zmod_cast_eq_natCast (m := 4) (Q := 192) rfl, hu,
        (hspec uf).2.2.2]) 0
    simp only [h, ne_eq, not_true_eq_false, decide_false, ↓reduceIte]
    rw [Fin.val_zero, Nat.zero_add] at hz
    exact hz
  · have hz := zmod_inv_neg_mul_add_val ((A.quotient 4 192 rfl).aF u)
      ((A.quotient 4 192 rfl).bF u) (aF uf) (aFInv uf) (bF uf) (hinvF uf)
      (by rw [AffineAPMFamily.quotient_aF, zmod_cast_eq_natCast (m := 4) (Q := 192) rfl, hu,
        (hspec uf).1])
      (by rw [AffineAPMFamily.quotient_bF, zmod_cast_eq_natCast (m := 4) (Q := 192) rfl, hu,
        (hspec uf).2.1]) 0
    simp only [h, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    rw [Fin.val_zero, Nat.zero_add] at hz
    exact hz

/-! ### Code `C_{10}` (`P = 768, n = 9216`) -/

private def c10AF : Fin 6 → ℕ | 0 => 557 | 1 => 161 | 2 => 385 | 3 => 737 | 4 => 721 | _ => 49
private def c10AFInv : Fin 6 → ℕ | 0 => 677 | 1 => 353 | 2 => 385 | 3 => 545 | 4 => 49 | _ => 721
private def c10BF : Fin 6 → ℕ | 0 => 626 | 1 => 624 | 2 => 704 | 3 => 592 | 4 => 760 | _ => 264
private def c10AG : Fin 6 → ℕ | 0 => 571 | 1 => 55 | 2 => 229 | 3 => 307 | 4 => 637 | _ => 121
private def c10AGInv : Fin 6 → ℕ | 0 => 499 | 1 => 391 | 2 => 493 | 3 => 763 | 4 => 469 | _ => 457
private def c10BG : Fin 6 → ℕ | 0 => 639 | 1 => 681 | 2 => 294 | 3 => 579 | 4 => 234 | _ => 660

/-- Affine APM data (`M = 6, P = 768`) for the representative `(3, 12)` code `C_{10}`. -/
def codeC10Family : AffineAPMFamily 6 768 :=
  mkAff6 768 c10AF c10AFInv c10BF c10AG c10AGInv c10BG (by decide) (by decide)

private lemma c10_spec : ∀ u : Fin 6,
    (codeC10Family.aF (u.val : ZMod 6) : ZMod 768).val = c10AF u ∧
    (codeC10Family.bF (u.val : ZMod 6)).val = c10BF u ∧
    (codeC10Family.aG (u.val : ZMod 6) : ZMod 768).val = c10AG u ∧
    (codeC10Family.bG (u.val : ZMod 6)).val = c10BG u :=
  mkAff6_spec c10AF c10AFInv c10BF c10AG c10AGInv c10BG (by decide) (by decide) (by decide)

/-- Explicit natural-number affine parameters `(a_F, b_F, a_G, b_G)` of `codeC10Family`. -/
theorem codeC10Family_params (u : Fin 6) :
    (codeC10Family.aF (u.val : ZMod 6) : ZMod 768).val =
      (match u.val with | 0 => 557 | 1 => 161 | 2 => 385 | 3 => 737 | 4 => 721 | _ => 49) ∧
    (codeC10Family.bF (u.val : ZMod 6)).val =
      (match u.val with | 0 => 626 | 1 => 624 | 2 => 704 | 3 => 592 | 4 => 760 | _ => 264) ∧
    (codeC10Family.aG (u.val : ZMod 6) : ZMod 768).val =
      (match u.val with | 0 => 571 | 1 => 55 | 2 => 229 | 3 => 307 | 4 => 637 | _ => 121) ∧
    (codeC10Family.bG (u.val : ZMod 6)).val =
      (match u.val with | 0 => 639 | 1 => 681 | 2 => 294 | 3 => 579 | 4 => 234 | _ => 660) := by
  fin_cases u <;> exact c10_spec _

/-- The `9216`-qubit CSS decomposition of `C_{10}` with `J = 3` active row blocks. -/
def codeC10 : CSSDecomposition (3 * 768) ((6 - 3) * 768) (3 * 768) ((6 - 3) * 768) (2 * 6 * 768) :=
  codeC10Family.toAPMFamily.toCSSDecomposition 3 (by decide)

/-- Defining equation for `codeC10`. -/
theorem codeC10_def :
    codeC10 = codeC10Family.toAPMFamily.toCSSDecomposition 3 (by decide) := by
  unfold codeC10
  rfl

/-- CSS orthogonality `H_X H_Z^{\mathsf T} = 0` for `C_{10}`. -/
theorem codeC10_orthog : codeC10.HX * codeC10.HZ.transpose = 0 :=
  orthog_six_three_of_nat codeC10Family c10AF c10BF c10AG c10BG c10_spec (by decide)

/-- Block-offset tuple `(16, 184, 72, 50, 48, 128, 3, 42, 84, 63, 105, 102)` mod `192` of the
latent `X`-type witness on `C_{10}`. -/
def c10AlphaOffsets : Fin 12 → Fin 192
  | ⟨0, _⟩ => 16 | ⟨1, _⟩ => 184 | ⟨2, _⟩ => 72 | ⟨3, _⟩ => 50
  | ⟨4, _⟩ => 48 | ⟨5, _⟩ => 128 | ⟨6, _⟩ => 3 | ⟨7, _⟩ => 42
  | ⟨8, _⟩ => 84 | ⟨9, _⟩ => 63 | ⟨10, _⟩ => 105 | _ => 102

/-- Weight-`48` latent `X`-type codeword on `C_{10}` obtained from
`u = e_0 + e_{192} + e_{384} + e_{576}` in the first latent `X` row block. -/
def c10LatWitness : Fin (2 * 6 * 768) → ZMod 2 :=
  latentPeriodicCoeff 4 192 rfl 0 0 ᵥ* codeC10.HXLat

private lemma c10LatWitness_eq_indicator :
    c10LatWitness = indicatorVec (periodicBlockSupport 4 192 rfl c10AlphaOffsets) := by
  have hind : c10LatWitness = indicatorVec (periodicBlockSupport 4 192 rfl
      (hxLatOffsets (codeC10Family.quotient 4 192 rfl) 0 0)) := by
    simpa [c10LatWitness, codeC10] using
      latentPeriodicCoeff_vecMul_lat_eq_indicator 4 192 codeC10Family rfl 0 0 false
  have hval : ∀ k : Fin 12, (hxLatOffsets (codeC10Family.quotient 4 192 rfl) 0 0 k).val =
      (if k.val / 6 = 0 then c10BF ⟨(k.val + 3) % 6, Nat.mod_lt _ (by decide)⟩ % 192
        else c10BG ⟨(k.val + 3) % 6, Nat.mod_lt _ (by decide)⟩ % 192) := fun k ↦ by
    let u : ZMod 6 := ((k.val % 6 : ℕ) : ZMod 6) - ((3 : ZMod 6) + ((0 : Fin 3).val : ZMod 6))
    let uf : Fin 6 := ⟨(k.val + 3) % 6, Nat.mod_lt _ (by decide)⟩
    have huf : (⟨u.val, ZMod.val_lt u⟩ : Fin 6) = uf := Fin.ext (by
      change u.val = _
      rw [show u = ((k.val % 6 : ℕ) : ZMod 6) - ((3 : ℕ) : ZMod 6) from rfl,
        zmod6_sub_nat (k.val % 6) 3 (Nat.mod_lt _ (by decide)) (by decide)]
      dsimp only [uf]
      omega)
    have hev := evalAff_quot_val codeC10Family (m := 4) (Q := 192) rfl
      c10AF c10BF c10AG c10BG c10_spec (decide (k.val / 6 = 0)) u 0
    rw [hxLatOffsets_apply]
    change (evalAff (codeC10Family.quotient 4 192 rfl) (decide (k.val / 6 = 0)) u 0).val = _
    rw [hev, huf]
    clear hev
    by_cases h : k.val / 6 = 0 <;> simp [h, uf]
  rw [hind]
  congr 2
  funext k
  apply Fin.ext
  rw [hval k]
  revert k
  decide

/-- Coordinate `(k, p)` of `c10LatWitness` equals `1` iff `p \equiv \alpha_k \pmod{192}` for
`\alpha = \text{c10AlphaOffsets}`. -/
theorem c10LatWitness_apply_offset (k : Fin 12) (p : Fin 768) :
    c10LatWitness (finProdFinEquiv (k, p)) =
      if p.val % 192 = (c10AlphaOffsets k).val then 1 else 0 := by
  rw [c10LatWitness_eq_indicator, indicatorVec_apply]
  have hmem := mem_periodicBlockSupport_iff 4 192 rfl c10AlphaOffsets (finProdFinEquiv (k, p))
  simp only [Equiv.symm_apply_apply, blockIndexEquiv_symm_apply] at hmem
  simp only [hmem]
  congr 1
  exact propext Fin.ext_iff

/-- The latent `X` witness `c10LatWitness` on `C_{10}` has Hamming weight `48`. -/
theorem c10LatWitness_hammingWeight : hammingWeight c10LatWitness = 48 := by
  rw [c10LatWitness_eq_indicator, hammingWeight_indicator, card_periodicBlockSupport]

private def c10Mask0 : ℕ := 0x4415115041101541441111151140544405104450054101545050115050550000
private def c10Mask1 : ℕ := 0x1555010140010545054400155545105404505154545415144501150554455505
private def c10Mask2 : ℕ := 0x415545014410000155504501044415544045551055100504015015111444114

/-- Latent `X`-distance upper bound `d_X^{(\mathrm{lat})} \le 48` and `d_X \le 48` for `C_{10}`. -/
theorem codeC10_latent_upper : codeC10.distXLat ≤ 48 ∧ codeC10.distX ≤ 48 := by
  have hker : (codeC10.HZ * codeC10.HXLat.transpose) *ᵥ latentPeriodicCoeff 4 192 rfl 0 0 = 0 :=
    latentPeriodicCoeff_ker 4 192 codeC10Family rfl false
      (comm_ne3_of_nat codeC10Family c10AF c10BF c10AG c10BG c10_spec (by decide))
      (quotient_comm3_of_nat codeC10Family rfl c10AF c10BF c10AG c10BG c10_spec (by decide)) 0 0
  have hw_ker : codeC10.HX *ᵥ multiBlockLift (2 * 6) (m := 3) (Q := 256) rfl
      (maskVec4 c10Mask0 c10Mask1 c10Mask2 0x1) = 0 :=
    hx_or_hxLat_lift_maskVec4_eq_zero codeC10Family c10AF c10BF c10AG c10BG c10_spec
      c10Mask0 c10Mask1 c10Mask2 0x1 false (by decide)
  have hrow : c10LatWitness ∉ codeC10.HX.generatedBy := by
    refine not_mem_generatedBy_of_dotProduct codeC10.HX hw_ker ?_
    rw [c10LatWitness_eq_indicator, dotProduct_periodic768_lift_maskVec4]
    decide
  have hlat := latent_upper_X codeC10 hker hrow
  rwa [show latentPeriodicCoeff 4 192 rfl 0 0 ᵥ* codeC10.HXLat = c10LatWitness from rfl,
    c10LatWitness_hammingWeight] at hlat

/-- Block-offset tuple `(15, 18, 33, 51, 12, 78, 112, 64, 144, 134, 120, 8)` mod `192` of the
latent `Z`-type witness on `C_{10}`. -/
def c10ZLatOffsets : Fin 12 → Fin 192
  | ⟨0, _⟩ => 15 | ⟨1, _⟩ => 18 | ⟨2, _⟩ => 33 | ⟨3, _⟩ => 51
  | ⟨4, _⟩ => 12 | ⟨5, _⟩ => 78 | ⟨6, _⟩ => 112 | ⟨7, _⟩ => 64
  | ⟨8, _⟩ => 144 | ⟨9, _⟩ => 134 | ⟨10, _⟩ => 120 | _ => 8

/-- Weight-`48` latent `Z`-type codeword on `C_{10}` obtained from
`u = e_0 + e_{192} + e_{384} + e_{576}` in the first latent `Z` row block. -/
def c10ZLatWitness : Fin (2 * 6 * 768) → ZMod 2 :=
  latentPeriodicCoeff 4 192 rfl 0 0 ᵥ* codeC10.HZLat

/-- Defining equation for `c10ZLatWitness`. -/
theorem c10ZLatWitness_def :
    c10ZLatWitness = latentPeriodicCoeff 4 192 rfl 0 0 ᵥ* codeC10.HZLat := by
  unfold c10ZLatWitness
  rfl

private lemma c10ZLatWitness_eq_indicator :
    c10ZLatWitness = indicatorVec (periodicBlockSupport 4 192 rfl c10ZLatOffsets) := by
  have hind : c10ZLatWitness = indicatorVec (periodicBlockSupport 4 192 rfl
      (hzLatOffsets (codeC10Family.quotient 4 192 rfl) 0 0)) := by
    simpa [c10ZLatWitness, codeC10] using
      latentPeriodicCoeff_vecMul_lat_eq_indicator 4 192 codeC10Family rfl 0 0 true
  rw [hind]
  congr 2
  funext k
  apply Fin.ext
  rw [hzLatOffsets_quot0_val codeC10Family c10AF c10BF c10AG c10BG c10AFInv c10AGInv c10_spec
    (by decide) (by decide) k]
  revert k
  decide

/-- The latent `Z` witness `c10ZLatWitness` on `C_{10}` has Hamming weight `48`. -/
theorem c10ZLatWitness_hammingWeight : hammingWeight c10ZLatWitness = 48 := by
  rw [c10ZLatWitness_eq_indicator, hammingWeight_indicator, card_periodicBlockSupport]

private def c10ZMask0 : ℕ := 0xc000000000000000000000000000000000000000000000000000000000000000
private def c10ZMask1 : ℕ := 0xbfe5e0311f07e8315ab98000a74367ac73864f46bfff9aa95cfb17c1dcfe160
private def c10ZMask2 : ℕ := 0x749c62999c02b3377bbcc45127b33d893c7b72e77f1ca460413c2d0d31cae5a0
private def c10ZMask3 : ℕ := 0x622e3aa3b2d7e38f39f676145c6d5a31d458a4ccd8a0b0fb46389976b9803cba

/-- Latent `Z`-distance upper bound `d_Z^{(\mathrm{lat})} \le 48` and `d_Z \le 48` for `C_{10}`. -/
theorem codeC10_latent_Z_upper : codeC10.distZLat ≤ 48 ∧ codeC10.distZ ≤ 48 := by
  have hker : (codeC10.HX * codeC10.HZLat.transpose) *ᵥ latentPeriodicCoeff 4 192 rfl 0 0 = 0 :=
    latentPeriodicCoeff_ker 4 192 codeC10Family rfl true
      (comm_ne3_of_nat codeC10Family c10AF c10BF c10AG c10BG c10_spec (by decide))
      (quotient_comm3_of_nat codeC10Family rfl c10AF c10BF c10AG c10BG c10_spec (by decide)) 0 0
  have hw_ker : codeC10.HZ *ᵥ multiBlockLift (2 * 6) (m := 3) (Q := 256) rfl
      (maskVec4 c10ZMask0 c10ZMask1 c10ZMask2 c10ZMask3) = 0 :=
    hz_lift_maskVec4_eq_zero codeC10Family c10AF c10BF c10AG c10BG c10AGInv c10_spec (by decide)
      c10ZMask0 c10ZMask1 c10ZMask2 c10ZMask3 (by decide)
  have hrow : c10ZLatWitness ∉ codeC10.HZ.generatedBy := by
    refine not_mem_generatedBy_of_dotProduct codeC10.HZ hw_ker ?_
    rw [c10ZLatWitness_eq_indicator, dotProduct_periodic768_lift_maskVec4]
    decide
  have hlat := latent_upper_Z codeC10 hker hrow
  rwa [show latentPeriodicCoeff 4 192 rfl 0 0 ᵥ* codeC10.HZLat = c10ZLatWitness from rfl,
    c10ZLatWitness_hammingWeight] at hlat

/-! ### Code `C_9` (`P = 768, n = 9216`) -/

private def c9AF : Fin 6 → ℕ | 0 => 763 | 1 => 679 | 2 => 397 | 3 => 61 | 4 => 697 | _ => 373
private def c9AFInv : Fin 6 → ℕ | 0 => 307 | 1 => 535 | 2 => 325 | 3 => 277 | 4 => 649 | _ => 733
private def c9BF : Fin 6 → ℕ | 0 => 435 | 1 => 69 | 2 => 330 | 3 => 18 | 4 => 612 | _ => 246
private def c9AG : Fin 6 → ℕ | 0 => 289 | 1 => 257 | 2 => 625 | 3 => 41 | 4 => 193 | _ => 449
private def c9AGInv : Fin 6 → ℕ | 0 => 481 | 1 => 257 | 2 => 145 | 3 => 281 | 4 => 577 | _ => 65
private def c9BG : Fin 6 → ℕ | 0 => 496 | 1 => 640 | 2 => 200 | 3 => 524 | 4 => 672 | _ => 672

/-- Affine APM data (`M = 6, P = 768`) for the representative `(3, 12)` code `C_9`. -/
def codeC9Family : AffineAPMFamily 6 768 :=
  mkAff6 768 c9AF c9AFInv c9BF c9AG c9AGInv c9BG (by decide) (by decide)

private lemma c9_spec : ∀ u : Fin 6,
    (codeC9Family.aF (u.val : ZMod 6) : ZMod 768).val = c9AF u ∧
    (codeC9Family.bF (u.val : ZMod 6)).val = c9BF u ∧
    (codeC9Family.aG (u.val : ZMod 6) : ZMod 768).val = c9AG u ∧
    (codeC9Family.bG (u.val : ZMod 6)).val = c9BG u :=
  mkAff6_spec c9AF c9AFInv c9BF c9AG c9AGInv c9BG (by decide) (by decide) (by decide)

/-- Explicit natural-number affine parameters `(a_F, b_F, a_G, b_G)` of `codeC9Family`. -/
theorem codeC9Family_params (u : Fin 6) :
    (codeC9Family.aF (u.val : ZMod 6) : ZMod 768).val =
      (match u.val with | 0 => 763 | 1 => 679 | 2 => 397 | 3 => 61 | 4 => 697 | _ => 373) ∧
    (codeC9Family.bF (u.val : ZMod 6)).val =
      (match u.val with | 0 => 435 | 1 => 69 | 2 => 330 | 3 => 18 | 4 => 612 | _ => 246) ∧
    (codeC9Family.aG (u.val : ZMod 6) : ZMod 768).val =
      (match u.val with | 0 => 289 | 1 => 257 | 2 => 625 | 3 => 41 | 4 => 193 | _ => 449) ∧
    (codeC9Family.bG (u.val : ZMod 6)).val =
      (match u.val with | 0 => 496 | 1 => 640 | 2 => 200 | 3 => 524 | 4 => 672 | _ => 672) := by
  fin_cases u <;> exact c9_spec _

/-- The `9216`-qubit CSS decomposition of `C_9` with `J = 3` active row blocks. -/
def codeC9 : CSSDecomposition (3 * 768) ((6 - 3) * 768) (3 * 768) ((6 - 3) * 768) (2 * 6 * 768) :=
  codeC9Family.toAPMFamily.toCSSDecomposition 3 (by decide)

/-- Defining equation for `codeC9`. -/
theorem codeC9_def :
    codeC9 = codeC9Family.toAPMFamily.toCSSDecomposition 3 (by decide) := by
  unfold codeC9
  rfl

/-- CSS orthogonality `H_X H_Z^{\mathsf T} = 0` for `C_9`. -/
theorem codeC9_orthog : codeC9.HX * codeC9.HZ.transpose = 0 :=
  orthog_six_three_of_nat codeC9Family c9AF c9BF c9AG c9BG c9_spec (by decide)

private def c9QuotList : List (Fin (2 * 6 * 192)) :=
  [mkCoord 192 0 97, mkCoord 192 0 117, mkCoord 192 1 145, mkCoord 192 2 29,
   mkCoord 192 4 77, mkCoord 192 4 141, mkCoord 192 5 5, mkCoord 192 5 125]

/-- Weight-`8` modulo-`192` quotient support on `C_9` lifting to a weight-`32` `4`-block-constant
nontrivial non-latent `X` logical operator. -/
def c9QuotSupport : Finset (Fin (2 * 6 * 192)) := c9QuotList.toFinset

private def c9HXMask0 : ℕ := 0xb12442467919bdddc599237558eb67a75b12b6dd28fdef41e775071dee2b6da1
private def c9HXMask1 : ℕ := 0x5d0dc4b08b78f13f022f3d9964434bd3721e8f3dfdb678aaab05dbcabc0eddc
private def c9HXMask2 : ℕ := 0x13fa11d842daa95ebeb792807d3c309af7ba5550537b8dcdaa95d5bf298b87a4
private def c9HXLatMask0 : ℕ := 0x2b36940e757c48e02893a40b5e55c7fd32d479df34c4eac2ed22456dc75b4702
private def c9HXLatMask1 : ℕ := 0x1f7822d27a54fb0d0295a6277fad67e4e8e70e8f586b782c54ce673354257cf
private def c9HXLatMask2 : ℕ := 0x16a7fce613290de8cb9752a3a26000711a78a0c0216603a99bf44c2ff01ebdbc

private lemma c9_not_mem_hx_or_lat (hnodup : c9QuotList.Nodup) (isLat : Bool) (m₀ m₁ m₂ m₃ : ℕ)
    (hcheck : checkNatHXMask4 c9AF c9BF m₀ m₁ m₂ m₃ isLat = true)
    (hdot : (c9QuotList.map fun idx ↦ ∑ q : Fin 4, bitZ2 (maskBlock m₀ m₁ m₂ m₃ idx.divNat)
      ((idx.modNat.val + 192 * q.val) % 256)).sum = 1) :
    multiBlockLift (2 * 6) (m := 4) (Q := 192) rfl (indicatorVec c9QuotSupport) ∉
      (if isLat then codeC9.HXLat else codeC9.HX).generatedBy := by
  have hw := hx_or_hxLat_lift_maskVec4_eq_zero codeC9Family c9AF c9BF c9AG c9BG c9_spec
    m₀ m₁ m₂ m₃ isLat hcheck
  refine not_mem_generatedBy_of_dotProduct _ (by cases isLat <;> exact hw) ?_
  rw [c9QuotSupport, dotProduct_lift192_lift_maskVec4 c9QuotList hnodup, hdot]

/-- Full-fiber `4`-block lift upper bound `d_X^{(\mathrm{nlat})} \le 32` and `d_X \le 32` for
`C_9`. -/
theorem codeC9_full_fiber_upper : codeC9.distXNLat ≤ 32 ∧ codeC9.distX ≤ 32 := by
  have hnodup : c9QuotList.Nodup := by decide
  have hker :
      ((codeC9Family.quotient 4 192 rfl).toAPMFamily.toCSSDecomposition 3 (by decide)).HZ *ᵥ
        indicatorVec c9QuotSupport = 0 :=
    (hz_deg2_of_evalNatHZ codeC9Family (m := 4) (Q := 192) rfl
      c9AF c9BF c9AG c9BG c9_spec c9QuotList hnodup (by decide)).2.2
  have hwt : hammingWeight (indicatorVec c9QuotSupport) = 8 := by
    rw [hammingWeight_indicator, c9QuotSupport, List.toFinset_card_of_nodup hnodup]
    rfl
  have hrow : multiBlockLift (2 * 6) (m := 4) (Q := 192) rfl (indicatorVec c9QuotSupport) ∉
      codeC9.HX.generatedBy :=
    c9_not_mem_hx_or_lat hnodup false c9HXMask0 c9HXMask1 c9HXMask2 0x3 (by decide) (by decide)
  have hnlat : multiBlockLift (2 * 6) (m := 4) (Q := 192) rfl (indicatorVec c9QuotSupport) ∉
      codeC9.HXLat.generatedBy :=
    c9_not_mem_hx_or_lat hnodup true c9HXLatMask0 c9HXLatMask1 c9HXLatMask2 0x11
      (by decide) (by decide)
  have hnlat_le := full_fiber_upper_X_nlat codeC9Family 3 (by decide) 4 192 rfl hker hrow hnlat
  have hx_le := full_fiber_upper_X codeC9Family 3 (by decide) 4 192 rfl hker hrow
  rw [hwt] at hnlat_le hx_le
  exact ⟨hnlat_le, hx_le⟩

private def c9AlphaOffsets : Fin 12 → Fin 192
  | ⟨0, _⟩ => 18 | ⟨1, _⟩ => 36 | ⟨2, _⟩ => 54 | ⟨3, _⟩ => 51
  | ⟨4, _⟩ => 69 | ⟨5, _⟩ => 138 | ⟨6, _⟩ => 140 | ⟨7, _⟩ => 96
  | ⟨8, _⟩ => 96 | ⟨9, _⟩ => 112 | ⟨10, _⟩ => 64 | _ => 8

/-- Weight-`48` latent `X`-type codeword on `C_9` obtained from
`u = e_0 + e_{192} + e_{384} + e_{576}` in the first latent `X` row block. -/
def c9LatWitness : Fin (2 * 6 * 768) → ZMod 2 :=
  latentPeriodicCoeff 4 192 rfl 0 0 ᵥ* codeC9.HXLat

private lemma c9LatWitness_eq_indicator :
    c9LatWitness = indicatorVec (periodicBlockSupport 4 192 rfl c9AlphaOffsets) := by
  have hind : c9LatWitness = indicatorVec (periodicBlockSupport 4 192 rfl
      (hxLatOffsets (codeC9Family.quotient 4 192 rfl) 0 0)) := by
    simpa [c9LatWitness, codeC9] using
      latentPeriodicCoeff_vecMul_lat_eq_indicator 4 192 codeC9Family rfl 0 0 false
  have hval : ∀ k : Fin 12, (hxLatOffsets (codeC9Family.quotient 4 192 rfl) 0 0 k).val =
      (if k.val / 6 = 0 then c9BF ⟨(k.val + 3) % 6, Nat.mod_lt _ (by decide)⟩ % 192
        else c9BG ⟨(k.val + 3) % 6, Nat.mod_lt _ (by decide)⟩ % 192) := fun k ↦ by
    let u : ZMod 6 := ((k.val % 6 : ℕ) : ZMod 6) - ((3 : ZMod 6) + ((0 : Fin 3).val : ZMod 6))
    let uf : Fin 6 := ⟨(k.val + 3) % 6, Nat.mod_lt _ (by decide)⟩
    have huf : (⟨u.val, ZMod.val_lt u⟩ : Fin 6) = uf := Fin.ext (by
      change u.val = _
      rw [show u = ((k.val % 6 : ℕ) : ZMod 6) - ((3 : ℕ) : ZMod 6) from rfl,
        zmod6_sub_nat (k.val % 6) 3 (Nat.mod_lt _ (by decide)) (by decide)]
      dsimp only [uf]
      omega)
    have hev := evalAff_quot_val codeC9Family (m := 4) (Q := 192) rfl
      c9AF c9BF c9AG c9BG c9_spec (decide (k.val / 6 = 0)) u 0
    rw [hxLatOffsets_apply]
    change (evalAff (codeC9Family.quotient 4 192 rfl) (decide (k.val / 6 = 0)) u 0).val = _
    rw [hev, huf]
    clear hev
    by_cases h : k.val / 6 = 0 <;> simp [h, uf]
  rw [hind]
  congr 2
  funext k
  apply Fin.ext
  rw [hval k]
  revert k
  decide

/-- The latent `X` witness `c9LatWitness` on `C_9` has Hamming weight `48`. -/
theorem c9LatWitness_hammingWeight : hammingWeight c9LatWitness = 48 := by
  rw [c9LatWitness_eq_indicator, hammingWeight_indicator, card_periodicBlockSupport]

/-- Latent `X`-distance upper bound `d_X^{(\mathrm{lat})} \le 48` and `d_X \le 48` for `C_9`. -/
theorem codeC9_latent_upper : codeC9.distXLat ≤ 48 ∧ codeC9.distX ≤ 48 := by
  have hker : (codeC9.HZ * codeC9.HXLat.transpose) *ᵥ latentPeriodicCoeff 4 192 rfl 0 0 = 0 :=
    latentPeriodicCoeff_ker 4 192 codeC9Family rfl false
      (comm_ne3_of_nat codeC9Family c9AF c9BF c9AG c9BG c9_spec (by decide))
      (quotient_comm3_of_nat codeC9Family rfl c9AF c9BF c9AG c9BG c9_spec (by decide)) 0 0
  have hw_ker : codeC9.HX *ᵥ multiBlockLift (2 * 6) (m := 3) (Q := 256) rfl
      (maskVec4 c9HXMask0 c9HXMask1 c9HXMask2 0x3) = 0 :=
    hx_or_hxLat_lift_maskVec4_eq_zero codeC9Family c9AF c9BF c9AG c9BG c9_spec
      c9HXMask0 c9HXMask1 c9HXMask2 0x3 false (by decide)
  have hrow : c9LatWitness ∉ codeC9.HX.generatedBy := by
    refine not_mem_generatedBy_of_dotProduct codeC9.HX hw_ker ?_
    rw [c9LatWitness_eq_indicator, dotProduct_periodic768_lift_maskVec4]
    decide
  have hlat := latent_upper_X codeC9 hker hrow
  rwa [show latentPeriodicCoeff 4 192 rfl 0 0 ᵥ* codeC9.HXLat = c9LatWitness from rfl,
    c9LatWitness_hammingWeight] at hlat

/-- Block-offset tuple `(20, 184, 64, 80, 96, 96, 6, 78, 141, 87, 162, 60)` mod `192` of the
latent `Z`-type witness on `C_9`. -/
def c9ZLatOffsets : Fin 12 → Fin 192
  | ⟨0, _⟩ => 20 | ⟨1, _⟩ => 184 | ⟨2, _⟩ => 64 | ⟨3, _⟩ => 80
  | ⟨4, _⟩ => 96 | ⟨5, _⟩ => 96 | ⟨6, _⟩ => 6 | ⟨7, _⟩ => 78
  | ⟨8, _⟩ => 141 | ⟨9, _⟩ => 87 | ⟨10, _⟩ => 162 | _ => 60

/-- Weight-`48` latent `Z`-type codeword on `C_9` obtained from
`u = e_0 + e_{192} + e_{384} + e_{576}` in the first latent `Z` row block. -/
def c9ZLatWitness : Fin (2 * 6 * 768) → ZMod 2 :=
  latentPeriodicCoeff 4 192 rfl 0 0 ᵥ* codeC9.HZLat

/-- Defining equation for `c9ZLatWitness`. -/
theorem c9ZLatWitness_def :
    c9ZLatWitness = latentPeriodicCoeff 4 192 rfl 0 0 ᵥ* codeC9.HZLat := by
  unfold c9ZLatWitness
  rfl

private lemma c9ZLatWitness_eq_indicator :
    c9ZLatWitness = indicatorVec (periodicBlockSupport 4 192 rfl c9ZLatOffsets) := by
  have hind : c9ZLatWitness = indicatorVec (periodicBlockSupport 4 192 rfl
      (hzLatOffsets (codeC9Family.quotient 4 192 rfl) 0 0)) := by
    simpa [c9ZLatWitness, codeC9] using
      latentPeriodicCoeff_vecMul_lat_eq_indicator 4 192 codeC9Family rfl 0 0 true
  rw [hind]
  congr 2
  funext k
  apply Fin.ext
  rw [hzLatOffsets_quot0_val codeC9Family c9AF c9BF c9AG c9BG c9AFInv c9AGInv c9_spec
    (by decide) (by decide) k]
  revert k
  decide

/-- The latent `Z` witness `c9ZLatWitness` on `C_9` has Hamming weight `48`. -/
theorem c9ZLatWitness_hammingWeight : hammingWeight c9ZLatWitness = 48 := by
  rw [c9ZLatWitness_eq_indicator, hammingWeight_indicator, card_periodicBlockSupport]

private def c9ZMask0 : ℕ := 0x1001100100000000000000000000000000000000000000000000000000000000
private def c9ZMask1 : ℕ := 0x1100011001100010011100001001000001011010101011001101010100000000
private def c9ZMask2 : ℕ := 0x1001111110011111101010011110110001010100101111110001100111101100
private def c9ZMask3 : ℕ := 0x1001111000001011100010111000101100001100101110111111011101100001

/-- Latent `Z`-distance upper bound `d_Z^{(\mathrm{lat})} \le 48` and `d_Z \le 48` for `C_9`. -/
theorem codeC9_latent_Z_upper : codeC9.distZLat ≤ 48 ∧ codeC9.distZ ≤ 48 := by
  have hker : (codeC9.HX * codeC9.HZLat.transpose) *ᵥ latentPeriodicCoeff 4 192 rfl 0 0 = 0 :=
    latentPeriodicCoeff_ker 4 192 codeC9Family rfl true
      (comm_ne3_of_nat codeC9Family c9AF c9BF c9AG c9BG c9_spec (by decide))
      (quotient_comm3_of_nat codeC9Family rfl c9AF c9BF c9AG c9BG c9_spec (by decide)) 0 0
  have hw_ker : codeC9.HZ *ᵥ multiBlockLift (2 * 6) (m := 3) (Q := 256) rfl
      (maskVec4 c9ZMask0 c9ZMask1 c9ZMask2 c9ZMask3) = 0 :=
    hz_lift_maskVec4_eq_zero codeC9Family c9AF c9BF c9AG c9BG c9AGInv c9_spec (by decide)
      c9ZMask0 c9ZMask1 c9ZMask2 c9ZMask3 (by decide)
  have hrow : c9ZLatWitness ∉ codeC9.HZ.generatedBy := by
    refine not_mem_generatedBy_of_dotProduct codeC9.HZ hw_ker ?_
    rw [c9ZLatWitness_eq_indicator, dotProduct_periodic768_lift_maskVec4]
    decide
  have hlat := latent_upper_Z codeC9 hker hrow
  rwa [show latentPeriodicCoeff 4 192 rfl 0 0 ᵥ* codeC9.HZLat = c9ZLatWitness from rfl,
    c9ZLatWitness_hammingWeight] at hlat

end Papers.arxiv_2604_15307

end
