module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bui Phuoc Minh, Songpon Sriwongsa, "Quantum
   fractional revival on zero-divisor graphs over $\mathbb{Z}_n$", arXiv:2605.00518,
   https://arxiv.org/abs/2605.00518. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00518.EquitablePartition
public import Papers.arxiv_2605_00518.ZeroDivisorSpectrum
public import Papers.arxiv_2605_00518.FractionalRevival

import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Cell Parallelism, Strong Cospectrality, and Support Exclusion

This module formalizes Section 5 of `arXiv:2605.00518v1` (*Quantum fractional revival on
zero-divisor graphs over $\mathbb{Z}_n$*, by Bui Phuoc Minh and Songpon Sriwongsa):

1. **Explicit eigenprojector formulas (`\label{charvec-projection}`)**: for a divisor cell `V_d`
   of `Γ(ℤ_n)` and `u ∈ V_d`, `E_0 e_u = e_u - |V_d|⁻¹ • 1_{V_d}` when `n ∤ d ^ 2` and `n ≠ 4`,
   and `E_{-1} e_u = e_u - |V_d|⁻¹ • 1_{V_d}` when `n ∣ d ^ 2` and `-1 ∉ σ(C(Υ_n))`.
2. **Parallelism within equitable cells (`\label{null-parallel}`, `\label{complete-parallel}`)**:
   in any null cell (`n ∤ d ^ 2`) or clique cell (`n ∣ d ^ 2` with `-1 ∉ σ(C(Υ_n))`) of size at
   least `2`, distinct vertices `u, v ∈ V_d` are parallel iff `|V_d| = 2`.
3. **Strong-cospectrality characterization (`\label{iff-strongly-cospectral}`)**: assuming
   `-1 ∉ σ(C(Υ_n))`, distinct vertices `u, v` of `Γ(ℤ_n)` are strongly cospectral iff they lie in
   the same cell `V_d` of `π_D` and `|V_d| = 2`.
4. **Support exclusions (`\label{notin-complete-support}`, `\label{notin-null-support}`,
   `\label{no-0-and-1}`)**: `0 ∉ Φ_u` for clique cells when `0 ∉ σ(C(Υ_n))`, `-1 ∉ Φ_u` for null
   cells when `-1 ∉ σ(C(Υ_n))`, and `0, -1 ∉ Φ_u` for singleton cells when `|V(Γ(ℤ_n))| > 1` and
   `-1 ∉ σ(Γ(ℤ_n))`.
5. **Non-existence of periodicity and proper fractional revival in `Γ(ℤ_18)`**: every vertex of
   `Γ(ℤ_18)` supports all four irrational eigenvalues of `C(Υ_18)`, ruling out periodicity and
   proper fractional revival between any two vertices.

## Main declarations

- `zdgCellVec`, `zdgCellVec_def`, `zdgCellVec_apply`
- `spectralProj_zero_mulVec_single_of_not_dvd_sq`,
  `spectralProj_neg_one_mulVec_single_of_dvd_sq`
- `areParallelVertices_iff_card_eq_two_of_not_dvd_sq`,
  `areParallelVertices_iff_card_eq_two_of_dvd_sq`
- `areStronglyCospectral_zeroDivisorGraph_iff`
- `zero_notMem_eigenvalueSupport_of_dvd_sq`, `neg_one_notMem_eigenvalueSupport_of_not_dvd_sq`,
  `zero_and_neg_one_notMem_eigenvalueSupport_of_singleton`
- `not_isPeriodicAt_zeroDivisorGraph_eighteen`,
  `not_hasProperFractionalRevival_zeroDivisorGraph_eighteen`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.00518v1`):
- Lines 754–776, 814–822 (`\label{charvec-projection}`): `zdgCellVec`,
  `spectralProj_zero_mulVec_single_of_not_dvd_sq`,
  `spectralProj_neg_one_mulVec_single_of_dvd_sq`.
- Theorem 5.2 (`\label{null-parallel}`, lines 726–795):
  `areParallelVertices_iff_card_eq_two_of_not_dvd_sq`.
- Proposition 5.3 (`\label{complete-parallel}`, lines 797–825):
  `areParallelVertices_iff_card_eq_two_of_dvd_sq`.
- Theorem 5.4 (`\label{iff-strongly-cospectral}`, lines 827–861):
  `areStronglyCospectral_zeroDivisorGraph_iff`.
- Theorem 5.5 (`\label{notin-complete-support}`, lines 867–884):
  `zero_notMem_eigenvalueSupport_of_dvd_sq`.
- Proposition 5.6 (`\label{notin-null-support}`, lines 886–900):
  `neg_one_notMem_eigenvalueSupport_of_not_dvd_sq`.
- Remark 5.7 (`\label{no-0-and-1}`, lines 902–909):
  `zero_and_neg_one_notMem_eigenvalueSupport_of_singleton`.
- Example (`main.tex` lines 1013–1021, `n = 18`):
  `not_isPeriodicAt_zeroDivisorGraph_eighteen`,
  `not_hasProperFractionalRevival_zeroDivisorGraph_eighteen`.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2605_00518

/-! ### 1. Cell Characteristic Vectors and Explicit Eigenprojectors -/

section CellProjection

/-- Characteristic vector `1_{V_d}` of the divisor cell `V_d = {x | zdgDivisor n x = d}` in
`Γ(ℤ_n)`. -/
def zdgCellVec (n : ℕ) [NeZero n] (d : properDivisorsFinset n) :
    Ring.nonZeroZeroDivisors (ZMod n) → ℝ :=
  fun x ↦ if zdgDivisor n x = d then 1 else 0

/-- Definitional unfolding of `zdgCellVec`. -/
theorem zdgCellVec_def (n : ℕ) [NeZero n] (d : properDivisorsFinset n) :
    zdgCellVec n d = fun x ↦ if zdgDivisor n x = d then 1 else 0 := rfl

/-- Entrywise evaluation of `zdgCellVec`. -/
@[simp, grind =]
theorem zdgCellVec_apply (n : ℕ) [NeZero n] (d : properDivisorsFinset n)
    (x : Ring.nonZeroZeroDivisors (ZMod n)) :
    zdgCellVec n d x = if zdgDivisor n x = d then 1 else 0 := rfl

private lemma cellCard_pos {n : ℕ} [NeZero n] {d : properDivisorsFinset n}
    {u : Ring.nonZeroZeroDivisors (ZMod n)} (hu : zdgDivisor n u = d) :
    0 < (Finset.univ.filter (fun x ↦ zdgDivisor n x = d)).card :=
  Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩

private lemma ne_four_of_two_le_cellCard {n : ℕ} [NeZero n] {d : properDivisorsFinset n}
    (hcard : 2 ≤ (Finset.univ.filter (fun x ↦ zdgDivisor n x = d)).card) : n ≠ 4 := by
  rintro rfl
  rw [card_filter_zdgDivisor_eq] at hcard
  have hp4 : properDivisorsFinset 4 = {2} := by decide
  have hd_mem : d.1 ∈ ({2} : Finset ℕ) := hp4 ▸ d.2
  rw [Finset.mem_singleton] at hd_mem
  rw [hd_mem] at hcard
  norm_num at hcard

private lemma adjMatrix_mulVec_zdgCellVec_of_ne {n : ℕ} [NeZero n]
    {d : properDivisorsFinset n} {u w : Ring.nonZeroZeroDivisors (ZMod n)}
    (hu : zdgDivisor n u = d) (hw : zdgDivisor n w ≠ d) :
    ((SimpleGraph.zeroDivisorGraph (ZMod n)).adjMatrix ℝ *ᵥ zdgCellVec n d) w =
      ((Finset.univ.filter (fun x ↦ zdgDivisor n x = d)).card : ℝ) *
        ((SimpleGraph.zeroDivisorGraph (ZMod n)).adjMatrix ℝ *ᵥ Pi.single u 1) w := by
  let G := SimpleGraph.zeroDivisorGraph (ZMod n)
  let S := Finset.univ.filter (fun x ↦ zdgDivisor n x = d)
  have hL : (G.adjMatrix ℝ *ᵥ zdgCellVec n d) w = ∑ x ∈ S, G.adjMatrix ℝ w x := by
    simp only [Matrix.mulVec, dotProduct, zdgCellVec_apply, S]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> ring
  have hR : ∑ x ∈ S, G.adjMatrix ℝ w x = (S.card : ℝ) * G.adjMatrix ℝ w u := by
    have hcongr : ∑ x ∈ S, G.adjMatrix ℝ w x = ∑ _x ∈ S, G.adjMatrix ℝ w u := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxd : zdgDivisor n x = d := (Finset.mem_filter.mp hx).2
      have hwx : w ≠ x := fun h ↦ hw (h ▸ hxd)
      have hwu : w ≠ u := fun h ↦ hw (h ▸ hu)
      have hgcd : Nat.gcd x.1.val n = Nat.gcd u.1.val n := by
        rw [← zdgDivisor_coe n x, ← zdgDivisor_coe n u, hxd, hu]
      have hadj : G.Adj w x ↔ G.Adj w u := by
        rw [G.adj_comm w x, G.adj_comm w u]
        exact ((forall_adj_iff_gcd_eq x u).mpr hgcd) w hwx hwu
      simp only [SimpleGraph.adjMatrix_apply, hadj]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hL, hR, Matrix.mulVec_single_one, Matrix.col_apply]

private lemma adjMatrix_mulVec_centered_of_not_dvd_sq {n : ℕ} [NeZero n]
    {d : properDivisorsFinset n} (hndvd : ¬ n ∣ d.1 ^ 2)
    {u : Ring.nonZeroZeroDivisors (ZMod n)} (hu : zdgDivisor n u = d) :
    let c := (((Finset.univ.filter (fun x ↦ zdgDivisor n x = d)).card : ℝ)⁻¹)
    (SimpleGraph.zeroDivisorGraph (ZMod n)).adjMatrix ℝ *ᵥ (Pi.single u 1 - c • zdgCellVec n d) =
      0 := by
  intro c
  let G := SimpleGraph.zeroDivisorGraph (ZMod n)
  let S := Finset.univ.filter (fun x ↦ zdgDivisor n x = d)
  have hc_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (cellCard_pos hu))
  ext w
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply]
  by_cases hwd : zdgDivisor n w = d
  · have hwu_not_adj : ¬ G.Adj w u := by
      by_cases hwu : w = u
      · subst hwu; exact G.loopless.irrefl w
      · intro hadj
        have hwd' : w ∈ ZMod.zeroDivisorStratum n d.1 := congrArg Subtype.val hwd
        have hud' : u ∈ ZMod.zeroDivisorStratum n d.1 := congrArg Subtype.val hu
        rw [ZMod.zeroDivisorGraph_adj_iff_dvd_mul hwd' hud' hwu, ← sq] at hadj
        exact hndvd hadj
    have h1 : (G.adjMatrix ℝ *ᵥ Pi.single u 1) w = 0 := by
      rw [Matrix.mulVec_single_one, Matrix.col_apply, SimpleGraph.adjMatrix_apply]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hwu_not_adj
    have h2 : (G.adjMatrix ℝ *ᵥ zdgCellVec n d) w = 0 := by
      simp only [Matrix.mulVec, dotProduct, zdgCellVec_apply]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      split_ifs with hxd
      · by_cases hwx : w = x
        · subst hwx; simp [SimpleGraph.adjMatrix_apply]
        · have hwd' : w ∈ ZMod.zeroDivisorStratum n d.1 := congrArg Subtype.val hwd
          have hxd' : x ∈ ZMod.zeroDivisorStratum n d.1 := congrArg Subtype.val hxd
          have hadj : ¬ G.Adj w x := fun hadj ↦ hndvd
            (sq d.1 ▸ (ZMod.zeroDivisorGraph_adj_iff_dvd_mul hwd' hxd' hwx).mp hadj)
          simp [SimpleGraph.adjMatrix_apply, hadj]
      · simp
    rw [h1, h2, mul_zero, sub_self]
  · rw [adjMatrix_mulVec_zdgCellVec_of_ne hu hwd]
    dsimp only [c, S]
    rw [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul, sub_self]

private lemma adjMatrix_mulVec_centered_of_dvd_sq {n : ℕ} [NeZero n]
    {d : properDivisorsFinset n} (hdvd : n ∣ d.1 ^ 2)
    {u : Ring.nonZeroZeroDivisors (ZMod n)} (hu : zdgDivisor n u = d) :
    let c := (((Finset.univ.filter (fun x ↦ zdgDivisor n x = d)).card : ℝ)⁻¹)
    (SimpleGraph.zeroDivisorGraph (ZMod n)).adjMatrix ℝ *ᵥ (Pi.single u 1 - c • zdgCellVec n d) =
      (-1 : ℝ) • (Pi.single u 1 - c • zdgCellVec n d) := by
  intro c
  let G := SimpleGraph.zeroDivisorGraph (ZMod n)
  let S := Finset.univ.filter (fun x ↦ zdgDivisor n x = d)
  have hc_pos : 1 ≤ S.card := cellCard_pos hu
  have hc_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext w
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Pi.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  by_cases hwd : zdgDivisor n w = d
  · have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwd⟩
    have hsum : (G.adjMatrix ℝ *ᵥ zdgCellVec n d) w = (S.card : ℝ) - 1 := by
      have hfilt : (G.adjMatrix ℝ *ᵥ zdgCellVec n d) w = ∑ x ∈ S, G.adjMatrix ℝ w x := by
        simp only [Matrix.mulVec, dotProduct, zdgCellVec_apply, S]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        split_ifs <;> ring
      rw [hfilt, ← Finset.add_sum_erase _ _ hwS]
      simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl, ↓reduceIte, zero_add]
      have hcongr : ∑ x ∈ S.erase w, (if G.Adj w x then (1 : ℝ) else 0) =
          ∑ _x ∈ S.erase w, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        obtain ⟨hxw, hxS⟩ := Finset.mem_erase.mp hx
        have hwd' : w ∈ ZMod.zeroDivisorStratum n d.1 := congrArg Subtype.val hwd
        have hxd' : x ∈ ZMod.zeroDivisorStratum n d.1 :=
          congrArg Subtype.val (Finset.mem_filter.mp hxS).2
        have hadj : G.Adj w x :=
          (ZMod.zeroDivisorGraph_adj_iff_dvd_mul hwd' hxd' hxw.symm).mpr (sq d.1 ▸ hdvd)
        simp [hadj]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hwS, nsmul_eq_mul, mul_one,
        Nat.cast_sub hc_pos, Nat.cast_one]
    have hc_mul : c * ((S.card : ℝ) - 1) = 1 - c := by
      dsimp only [c, S]
      rw [mul_sub, inv_mul_cancel₀ hc_ne, mul_one]
    rw [hsum, hc_mul]
    by_cases hwu : w = u
    · subst hwu
      rw [Matrix.mulVec_single_one, Matrix.col_apply, SimpleGraph.adjMatrix_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (G.loopless.irrefl w)),
        Pi.single_eq_same, zdgCellVec_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hu h)]
      ring
    · have hwd' : w ∈ ZMod.zeroDivisorStratum n d.1 := congrArg Subtype.val hwd
      have hud' : u ∈ ZMod.zeroDivisorStratum n d.1 := congrArg Subtype.val hu
      have hadj : G.Adj w u :=
        (ZMod.zeroDivisorGraph_adj_iff_dvd_mul hwd' hud' hwu).mpr (sq d.1 ▸ hdvd)
      rw [Matrix.mulVec_single_one, Matrix.col_apply, SimpleGraph.adjMatrix_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd hadj h), Pi.single_eq_of_ne hwu,
        zdgCellVec_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hwd h)]
      ring
  · have hwu : w ≠ u := fun h ↦ hwd (h ▸ hu)
    rw [adjMatrix_mulVec_zdgCellVec_of_ne hu hwd]
    dsimp only [c, S]
    rw [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul, sub_self,
      Pi.single_eq_of_ne hwu, zdgCellVec_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hwd)]
    ring

private lemma spectralProj_mulVec_zdgCellVec_eq_zero {n : ℕ} [NeZero n]
    (d : properDivisorsFinset n) {θ : ℝ}
    (hθ : ¬ (upsilonSymQuotMatrix n).charpoly.IsRoot θ) :
    (SimpleGraph.zeroDivisorGraph (ZMod n)).spectralProj θ *ᵥ zdgCellVec n d = 0 := by
  have hθ' : ¬ (zdgQuotientMatrix n).charpoly.IsRoot θ := by
    rwa [← charpoly_upsilonSymQuotMatrix_eq_zdgQuotientMatrix n]
  exact spectralProj_mulVec_eq_zero_of_const_fibers (isEquitablePartition_zdgDivisor n) hθ'
    fun x y hxy ↦ by simp [zdgCellVec_apply, hxy]

/-- **Explicit zero-eigenprojector formula (`\label{charvec-projection}`)**: if `n ∤ d ^ 2`,
`n ≠ 4`, and `u` belongs to cell `V_d`, then `E_0 e_u = e_u - |V_d|⁻¹ • 1_{V_d}`. -/
theorem spectralProj_zero_mulVec_single_of_not_dvd_sq {n : ℕ} [NeZero n] (hn4 : n ≠ 4)
    {d : properDivisorsFinset n} (hndvd : ¬ n ∣ d.1 ^ 2)
    {u : Ring.nonZeroZeroDivisors (ZMod n)} (hu : zdgDivisor n u = d) :
    (SimpleGraph.zeroDivisorGraph (ZMod n)).spectralProj 0 *ᵥ Pi.single u 1 =
      Pi.single u 1 -
        (((Finset.univ.filter (fun x ↦ zdgDivisor n x = d)).card : ℝ)⁻¹) • zdgCellVec n d := by
  let G := SimpleGraph.zeroDivisorGraph (ZMod n)
  let c := (((Finset.univ.filter (fun x ↦ zdgDivisor n x = d)).card : ℝ)⁻¹)
  let m := c • zdgCellVec n d
  let z := Pi.single u 1 - m
  have hm : G.spectralProj 0 *ᵥ m = 0 := by
    rw [Matrix.mulVec_smul,
      spectralProj_mulVec_zdgCellVec_eq_zero d
        (not_isRoot_zero_charpoly_upsilonSymQuotMatrix n hn4),
      smul_zero]
  have hz_eig : G.adjMatrix ℝ *ᵥ z = (0 : ℝ) • z := by
    rw [zero_smul]
    exact adjMatrix_mulVec_centered_of_not_dvd_sq hndvd hu
  have hz : G.spectralProj 0 *ᵥ z = z := G.spectralProj_mulVec_eq_self hz_eig
  calc G.spectralProj 0 *ᵥ Pi.single u 1
      = G.spectralProj 0 *ᵥ (m + z) := by simp [z]
    _ = G.spectralProj 0 *ᵥ m + G.spectralProj 0 *ᵥ z := Matrix.mulVec_add _ _ _
    _ = z := by rw [hm, hz, zero_add]

/-- **Explicit `(-1)`-eigenprojector formula (`\label{charvec-projection}`)**: if `n ∣ d ^ 2`,
`-1` is not an eigenvalue of `C(Υ_n)`, and `u` belongs to cell `V_d`, then
`E_{-1} e_u = e_u - |V_d|⁻¹ • 1_{V_d}`. -/
theorem spectralProj_neg_one_mulVec_single_of_dvd_sq {n : ℕ} [NeZero n]
    (hneg1 : ¬ (upsilonSymQuotMatrix n).charpoly.IsRoot (-1))
    {d : properDivisorsFinset n} (hdvd : n ∣ d.1 ^ 2)
    {u : Ring.nonZeroZeroDivisors (ZMod n)} (hu : zdgDivisor n u = d) :
    (SimpleGraph.zeroDivisorGraph (ZMod n)).spectralProj (-1) *ᵥ Pi.single u 1 =
      Pi.single u 1 -
        (((Finset.univ.filter (fun x ↦ zdgDivisor n x = d)).card : ℝ)⁻¹) • zdgCellVec n d := by
  let G := SimpleGraph.zeroDivisorGraph (ZMod n)
  let c := (((Finset.univ.filter (fun x ↦ zdgDivisor n x = d)).card : ℝ)⁻¹)
  let m := c • zdgCellVec n d
  let z := Pi.single u 1 - m
  have hm : G.spectralProj (-1) *ᵥ m = 0 := by
    rw [Matrix.mulVec_smul, spectralProj_mulVec_zdgCellVec_eq_zero d hneg1, smul_zero]
  have hz : G.spectralProj (-1) *ᵥ z = z :=
    G.spectralProj_mulVec_eq_self (adjMatrix_mulVec_centered_of_dvd_sq hdvd hu)
  calc G.spectralProj (-1) *ᵥ Pi.single u 1
      = G.spectralProj (-1) *ᵥ (m + z) := by simp [z]
    _ = G.spectralProj (-1) *ᵥ m + G.spectralProj (-1) *ᵥ z := Matrix.mulVec_add _ _ _
    _ = z := by rw [hm, hz, zero_add]

end CellProjection

/-! ### 2. Parallelism and Strong Cospectrality Within Divisor Cells -/

section CellParallelAndStronglyCospectral

private lemma card_eq_two_of_proj_eq_smul {n : ℕ} [NeZero n]
    {d : properDivisorsFinset n}
    (hcard : 2 ≤ (Finset.univ.filter (fun x ↦ zdgDivisor n x = d)).card)
    {a b : Ring.nonZeroZeroDivisors (ZMod n)}
    (ha : zdgDivisor n a = d) (hb : zdgDivisor n b = d) (hab : a ≠ b) {μ c : ℝ}
    (hproj_a : (SimpleGraph.zeroDivisorGraph (ZMod n)).spectralProj μ *ᵥ Pi.single a 1 =
      Pi.single a 1 -
        (((Finset.univ.filter (fun x ↦ zdgDivisor n x = d)).card : ℝ)⁻¹) • zdgCellVec n d)
    (hproj_b : (SimpleGraph.zeroDivisorGraph (ZMod n)).spectralProj μ *ᵥ Pi.single b 1 =
      Pi.single b 1 -
        (((Finset.univ.filter (fun x ↦ zdgDivisor n x = d)).card : ℝ)⁻¹) • zdgCellVec n d)
    (hpar : (SimpleGraph.zeroDivisorGraph (ZMod n)).spectralProj μ *ᵥ Pi.single a 1 =
      c • ((SimpleGraph.zeroDivisorGraph (ZMod n)).spectralProj μ *ᵥ Pi.single b 1)) :
    (Finset.univ.filter (fun x ↦ zdgDivisor n x = d)).card = 2 := by
  set k : ℝ := ((Finset.univ.filter (fun x ↦ zdgDivisor n x = d)).card : ℝ)
  have hk_ge : 2 ≤ k := by dsimp only [k]; exact_mod_cast hcard
  have hk_ne : k ≠ 0 := by linarith
  have ha_eval := congrFun hpar a
  have hb_eval := congrFun hpar b
  rw [hproj_a, hproj_b] at ha_eval hb_eval
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
    Pi.single_eq_of_ne hab, Pi.single_eq_of_ne hab.symm, zdgCellVec_apply, ha, hb, ↓reduceIte,
    mul_one, zero_sub] at ha_eval hb_eval
  have hc1 : k - 1 = -c := by
    have := congrArg (k * ·) ha_eval
    field_simp [hk_ne] at this
    exact this
  have hc2 : -1 = c * (k - 1) := by
    have := congrArg (k * ·) hb_eval
    rw [mul_neg, mul_inv_cancel₀ hk_ne, ← mul_assoc, mul_comm k c, mul_assoc, mul_sub, mul_one,
      mul_inv_cancel₀ hk_ne] at this
    exact this
  have hsq : (k - 2) * k = 0 := by linear_combination hc2 + (k - 1) * hc1
  have hk2 : k = 2 := by
    rcases mul_eq_zero.mp hsq with h | h
    · linarith
    · exact absurd h hk_ne
  exact Nat.cast_injective (by simpa [k] using hk2)

private lemma areParallelVertices_of_card_eq_two {n : ℕ} [NeZero n]
    {d : properDivisorsFinset n}
    (hcard : (Finset.univ.filter (fun x ↦ zdgDivisor n x = d)).card = 2)
    {u v : Ring.nonZeroZeroDivisors (ZMod n)}
    (hu : zdgDivisor n u = d) (hv : zdgDivisor n v = d) (hne : u ≠ v) {μ : ℝ}
    (htwin_eig : twinEigenvalue (SimpleGraph.zeroDivisorGraph (ZMod n)) u v = μ)
    (hproj_u : (SimpleGraph.zeroDivisorGraph (ZMod n)).spectralProj μ *ᵥ Pi.single u 1 =
      Pi.single u 1 -
        (((Finset.univ.filter (fun x ↦ zdgDivisor n x = d)).card : ℝ)⁻¹) • zdgCellVec n d)
    (hproj_v : (SimpleGraph.zeroDivisorGraph (ZMod n)).spectralProj μ *ᵥ Pi.single v 1 =
      Pi.single v 1 -
        (((Finset.univ.filter (fun x ↦ zdgDivisor n x = d)).card : ℝ)⁻¹) • zdgCellVec n d) :
    AreParallelVertices (SimpleGraph.zeroDivisorGraph (ZMod n)) u v := by
  let G := SimpleGraph.zeroDivisorGraph (ZMod n)
  let S := Finset.univ.filter (fun x ↦ zdgDivisor n x = d)
  have htwins : AreTwins G u v :=
    ⟨hne, (forall_adj_iff_gcd_eq u v).mpr (by rw [← zdgDivisor_coe, ← zdgDivisor_coe, hu, hv])⟩
  have hS_eq : S = {u, v} := by
    refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
      (by rw [hcard, Finset.card_pair hne])).symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx
    · rw [hx]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
    · rw [hx]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
  have hcell_eq : zdgCellVec n d = Pi.single u 1 + Pi.single v 1 := by
    ext x
    have hx_iff : zdgDivisor n x = d ↔ x = u ∨ x = v := by
      have hm := Finset.ext_iff.mp hS_eq x
      simpa [S] using hm
    by_cases hxu : x = u
    · subst hxu; simp [zdgCellVec_apply, hu, hne]
    · by_cases hxv : x = v
      · subst hxv; simp [zdgCellVec_apply, hv, hne.symm]
      · have hnot : zdgDivisor n x ≠ d := fun h ↦ (hx_iff.mp h).elim hxu hxv
        simp [zdgCellVec_apply, hnot, hxu, hxv]
  intro θ
  by_cases hθ : θ = μ
  · subst hθ
    refine Or.inl ⟨-1, ?_⟩
    rw [hproj_u, hproj_v, hcard, hcell_eq]
    ext x
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Nat.cast_ofNat]
    ring
  · refine Or.inl ⟨1, ?_⟩
    rw [one_smul]
    exact spectralProj_mulVec_single_eq_of_ne_twinEigenvalue htwins (htwin_eig ▸ hθ)

/-- **Theorem 5.2 (`\label{null-parallel}`)**: in a null cell `V_d` (`n ∤ d ^ 2`) of size
`|V_d| ≥ 2`, two distinct vertices `u, v ∈ V_d` are parallel in `Γ(ℤ_n)` if and only if
`|V_d| = 2`. -/
theorem areParallelVertices_iff_card_eq_two_of_not_dvd_sq {n : ℕ} [NeZero n]
    {d : properDivisorsFinset n} (hndvd : ¬ n ∣ d.1 ^ 2)
    (hcard : 2 ≤ (Finset.univ.filter (fun x ↦ zdgDivisor n x = d)).card)
    {u v : Ring.nonZeroZeroDivisors (ZMod n)}
    (hu : zdgDivisor n u = d) (hv : zdgDivisor n v = d) (hne : u ≠ v) :
    AreParallelVertices (SimpleGraph.zeroDivisorGraph (ZMod n)) u v ↔
      (Finset.univ.filter (fun x ↦ zdgDivisor n x = d)).card = 2 := by
  have hn4 : n ≠ 4 := ne_four_of_two_le_cellCard hcard
  have hproj_u := spectralProj_zero_mulVec_single_of_not_dvd_sq hn4 hndvd hu
  have hproj_v := spectralProj_zero_mulVec_single_of_not_dvd_sq hn4 hndvd hv
  constructor
  · intro hp
    rcases hp 0 with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact card_eq_two_of_proj_eq_smul hcard hu hv hne hproj_u hproj_v hc
    · exact card_eq_two_of_proj_eq_smul hcard hv hu hne.symm hproj_v hproj_u hc
  · intro hcard2
    have hnot_adj : ¬ (SimpleGraph.zeroDivisorGraph (ZMod n)).Adj u v := by
      intro hadj
      have hud' : u ∈ ZMod.zeroDivisorStratum n d.1 := congrArg Subtype.val hu
      have hvd' : v ∈ ZMod.zeroDivisorStratum n d.1 := congrArg Subtype.val hv
      exact hndvd (sq d.1 ▸ (ZMod.zeroDivisorGraph_adj_iff_dvd_mul hud' hvd' hne).mp hadj)
    exact areParallelVertices_of_card_eq_two hcard2 hu hv hne
      (twinEigenvalue_of_not_adj _ hnot_adj) hproj_u hproj_v

/-- **Proposition 5.3 (`\label{complete-parallel}`)**: in a clique cell `V_d` (`n ∣ d ^ 2`) of
size `|V_d| ≥ 2`, if `-1` is not an eigenvalue of `C(Υ_n)`, then two distinct vertices `u, v ∈ V_d`
are parallel in `Γ(ℤ_n)` if and only if `|V_d| = 2`. -/
theorem areParallelVertices_iff_card_eq_two_of_dvd_sq {n : ℕ} [NeZero n]
    {d : properDivisorsFinset n} (hdvd : n ∣ d.1 ^ 2)
    (hneg1 : ¬ (upsilonSymQuotMatrix n).charpoly.IsRoot (-1))
    (hcard : 2 ≤ (Finset.univ.filter (fun x ↦ zdgDivisor n x = d)).card)
    {u v : Ring.nonZeroZeroDivisors (ZMod n)}
    (hu : zdgDivisor n u = d) (hv : zdgDivisor n v = d) (hne : u ≠ v) :
    AreParallelVertices (SimpleGraph.zeroDivisorGraph (ZMod n)) u v ↔
      (Finset.univ.filter (fun x ↦ zdgDivisor n x = d)).card = 2 := by
  have hproj_u := spectralProj_neg_one_mulVec_single_of_dvd_sq hneg1 hdvd hu
  have hproj_v := spectralProj_neg_one_mulVec_single_of_dvd_sq hneg1 hdvd hv
  constructor
  · intro hp
    rcases hp (-1) with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact card_eq_two_of_proj_eq_smul hcard hu hv hne hproj_u hproj_v hc
    · exact card_eq_two_of_proj_eq_smul hcard hv hu hne.symm hproj_v hproj_u hc
  · intro hcard2
    have hadj : (SimpleGraph.zeroDivisorGraph (ZMod n)).Adj u v := by
      have hud' : u ∈ ZMod.zeroDivisorStratum n d.1 := congrArg Subtype.val hu
      have hvd' : v ∈ ZMod.zeroDivisorStratum n d.1 := congrArg Subtype.val hv
      exact (ZMod.zeroDivisorGraph_adj_iff_dvd_mul hud' hvd' hne).mpr (sq d.1 ▸ hdvd)
    exact areParallelVertices_of_card_eq_two hcard2 hu hv hne
      (twinEigenvalue_of_adj _ hadj) hproj_u hproj_v

/-- **Theorem 5.4 (`\label{iff-strongly-cospectral}`)**: assuming `-1` is not an eigenvalue of
`C(Υ_n)`, two distinct vertices `u` and `v` of `Γ(ℤ_n)` are strongly cospectral if and only if
they lie in the same cell of `π_D` and that cell has size `2`. -/
theorem areStronglyCospectral_zeroDivisorGraph_iff {n : ℕ} [NeZero n]
    (hneg1 : ¬ (upsilonSymQuotMatrix n).charpoly.IsRoot (-1))
    {u v : Ring.nonZeroZeroDivisors (ZMod n)} (hne : u ≠ v) :
    (SimpleGraph.zeroDivisorGraph (ZMod n)).AreStronglyCospectral u v ↔
      zdgDivisor n u = zdgDivisor n v ∧
        (Finset.univ.filter (fun x ↦ zdgDivisor n x = zdgDivisor n u)).card = 2 := by
  let G := SimpleGraph.zeroDivisorGraph (ZMod n)
  constructor
  · intro hsc
    have hdiv : zdgDivisor n u = zdgDivisor n v :=
      Subtype.ext (degree_eq_imp_gcd_eq (SimpleGraph.AreStronglyCospectral.degree_eq hsc))
    have hcard : 2 ≤ (Finset.univ.filter (fun x ↦ zdgDivisor n x = zdgDivisor n u)).card := by
      have hsub : ({u, v} : Finset (Ring.nonZeroZeroDivisors (ZMod n))) ⊆
          Finset.univ.filter (fun x ↦ zdgDivisor n x = zdgDivisor n u) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | hx
        · rw [hx]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩
        · rw [hx]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hdiv.symm⟩
      have hle := Finset.card_le_card hsub
      rwa [Finset.card_pair hne] at hle
    have hp := areParallelVertices_of_areStronglyCospectral hsc
    refine ⟨hdiv, ?_⟩
    by_cases hdvd : n ∣ (zdgDivisor n u).1 ^ 2
    · exact (areParallelVertices_iff_card_eq_two_of_dvd_sq hdvd hneg1 hcard rfl hdiv.symm hne).mp hp
    · exact (areParallelVertices_iff_card_eq_two_of_not_dvd_sq hdvd hcard rfl hdiv.symm hne).mp hp
  · rintro ⟨hdiv, hcard2⟩
    have htwins : AreTwins G u v :=
      ⟨hne, (forall_adj_iff_gcd_eq u v).mpr (congrArg Subtype.val hdiv)⟩
    refine (areParallelVertices_iff_areStronglyCospectral_of_areTwins htwins).mp ?_
    by_cases hdvd : n ∣ (zdgDivisor n u).1 ^ 2
    · exact (areParallelVertices_iff_card_eq_two_of_dvd_sq
        hdvd hneg1 (by omega) rfl hdiv.symm hne).mpr hcard2
    · exact (areParallelVertices_iff_card_eq_two_of_not_dvd_sq
        hdvd (by omega) rfl hdiv.symm hne).mpr hcard2

end CellParallelAndStronglyCospectral

/-! ### 3. Eigenvalue Support Exclusions -/

section SupportExclusions

/-- **Theorem 5.5 (`\label{notin-complete-support}`)**: if `V_d` is a clique cell (`n ∣ d ^ 2`)
and `0` is not an eigenvalue of `C(Υ_n)`, then `E_0 e_u = 0` and `0 ∉ Φ_u` for every `u ∈ V_d`. -/
theorem zero_notMem_eigenvalueSupport_of_dvd_sq {n : ℕ} [NeZero n]
    {d : properDivisorsFinset n} (hdvd : n ∣ d.1 ^ 2)
    (hzero : ¬ (upsilonSymQuotMatrix n).charpoly.IsRoot 0)
    {u : Ring.nonZeroZeroDivisors (ZMod n)} (hu : zdgDivisor n u = d) :
    (SimpleGraph.zeroDivisorGraph (ZMod n)).spectralProj 0 *ᵥ Pi.single u 1 = 0 ∧
      (0 : ℝ) ∉ (SimpleGraph.zeroDivisorGraph (ZMod n)).eigenvalueSupport u := by
  let G := SimpleGraph.zeroDivisorGraph (ZMod n)
  let c := (((Finset.univ.filter (fun x ↦ zdgDivisor n x = d)).card : ℝ)⁻¹)
  let m := c • zdgCellVec n d
  let z := Pi.single u 1 - m
  have hm : G.spectralProj 0 *ᵥ m = 0 := by
    rw [Matrix.mulVec_smul, spectralProj_mulVec_zdgCellVec_eq_zero d hzero, smul_zero]
  have hz : G.spectralProj 0 *ᵥ z = 0 := by
    have hz_eig := adjMatrix_mulVec_centered_of_dvd_sq hdvd hu
    calc G.spectralProj 0 *ᵥ z
        = (G.spectralProj 0 * G.spectralProj (-1)) *ᵥ z := by
            rw [← Matrix.mulVec_mulVec, G.spectralProj_mulVec_eq_self hz_eig]
      _ = 0 := by
            rw [G.spectralProj_mul_spectralProj_of_ne (by norm_num : (0 : ℝ) ≠ -1),
              Matrix.zero_mulVec]
  have hproj : G.spectralProj 0 *ᵥ Pi.single u 1 = 0 := by
    calc G.spectralProj 0 *ᵥ Pi.single u 1
        = G.spectralProj 0 *ᵥ (m + z) := by simp [z]
      _ = G.spectralProj 0 *ᵥ m + G.spectralProj 0 *ᵥ z := Matrix.mulVec_add _ _ _
      _ = 0 := by rw [hm, hz, add_zero]
  exact ⟨hproj, fun hmem ↦ ((G.mem_eigenvalueSupport_iff u 0).mp hmem) hproj⟩

/-- **Proposition 5.6 (`\label{notin-null-support}`)**: if `V_d` is a null cell (`n ∤ d ^ 2`)
and `-1` is not an eigenvalue of `C(Υ_n)`, then `E_{-1} e_u = 0` and `-1 ∉ Φ_u` for every
`u ∈ V_d`. -/
theorem neg_one_notMem_eigenvalueSupport_of_not_dvd_sq {n : ℕ} [NeZero n]
    {d : properDivisorsFinset n} (hndvd : ¬ n ∣ d.1 ^ 2)
    (hneg1 : ¬ (upsilonSymQuotMatrix n).charpoly.IsRoot (-1))
    {u : Ring.nonZeroZeroDivisors (ZMod n)} (hu : zdgDivisor n u = d) :
    (SimpleGraph.zeroDivisorGraph (ZMod n)).spectralProj (-1) *ᵥ Pi.single u 1 = 0 ∧
      (-1 : ℝ) ∉ (SimpleGraph.zeroDivisorGraph (ZMod n)).eigenvalueSupport u := by
  let G := SimpleGraph.zeroDivisorGraph (ZMod n)
  let c := (((Finset.univ.filter (fun x ↦ zdgDivisor n x = d)).card : ℝ)⁻¹)
  let m := c • zdgCellVec n d
  let z := Pi.single u 1 - m
  have hm : G.spectralProj (-1) *ᵥ m = 0 := by
    rw [Matrix.mulVec_smul, spectralProj_mulVec_zdgCellVec_eq_zero d hneg1, smul_zero]
  have hz : G.spectralProj (-1) *ᵥ z = 0 := by
    have hz_eig : G.adjMatrix ℝ *ᵥ z = (0 : ℝ) • z := by
      rw [zero_smul]
      exact adjMatrix_mulVec_centered_of_not_dvd_sq hndvd hu
    calc G.spectralProj (-1) *ᵥ z
        = (G.spectralProj (-1) * G.spectralProj 0) *ᵥ z := by
            rw [← Matrix.mulVec_mulVec, G.spectralProj_mulVec_eq_self hz_eig]
      _ = 0 := by
            rw [G.spectralProj_mul_spectralProj_of_ne (by norm_num : (-1 : ℝ) ≠ 0),
              Matrix.zero_mulVec]
  have hproj : G.spectralProj (-1) *ᵥ Pi.single u 1 = 0 := by
    calc G.spectralProj (-1) *ᵥ Pi.single u 1
        = G.spectralProj (-1) *ᵥ (m + z) := by simp [z]
      _ = G.spectralProj (-1) *ᵥ m + G.spectralProj (-1) *ᵥ z := Matrix.mulVec_add _ _ _
      _ = 0 := by rw [hm, hz, add_zero]
  exact ⟨hproj, fun hmem ↦ ((G.mem_eigenvalueSupport_iff u (-1)).mp hmem) hproj⟩

/-- **Remark 5.7 (`\label{no-0-and-1}`)**: if `|V(Γ(ℤ_n))| > 1`, `V_d = {u}` is a singleton cell,
and `-1 ∉ σ(Γ(ℤ_n))`, then neither `0` nor `-1` lies in `Φ_u`. -/
theorem zero_and_neg_one_notMem_eigenvalueSupport_of_singleton {n : ℕ} [NeZero n]
    (horder : 1 < Fintype.card (Ring.nonZeroZeroDivisors (ZMod n)))
    {d : properDivisorsFinset n}
    (hsing : (Finset.univ.filter (fun x ↦ zdgDivisor n x = d)).card = 1)
    {u : Ring.nonZeroZeroDivisors (ZMod n)} (hu : zdgDivisor n u = d)
    (hspec : (-1 : ℝ) ∉ (SimpleGraph.zeroDivisorGraph (ZMod n)).spectrumMultiset) :
    (0 : ℝ) ∉ (SimpleGraph.zeroDivisorGraph (ZMod n)).eigenvalueSupport u ∧
      (-1 : ℝ) ∉ (SimpleGraph.zeroDivisorGraph (ZMod n)).eigenvalueSupport u := by
  let G := SimpleGraph.zeroDivisorGraph (ZMod n)
  have hneg1 : (-1 : ℝ) ∉ G.eigenvalueSupport u := by
    intro hmem
    have hroot := G.eigenvalueSupport_subset_roots u hmem
    rw [Multiset.mem_toFinset, ← G.spectrumMultiset_def] at hroot
    exact hspec hroot
  have hn4 : n ≠ 4 := by
    rintro rfl
    have h4 : Fintype.card (Ring.nonZeroZeroDivisors (ZMod 4)) = 1 := by
      rw [card_nonZeroZeroDivisors_eq_sub_totient 4 (by omega)]
      decide
    omega
  refine ⟨?_, hneg1⟩
  by_cases hdvd : n ∣ d.1 ^ 2
  · exact (zero_notMem_eigenvalueSupport_of_dvd_sq hdvd
      (not_isRoot_zero_charpoly_upsilonSymQuotMatrix n hn4) hu).2
  · have hproj := spectralProj_zero_mulVec_single_of_not_dvd_sq hn4 hdvd hu
    have hS_eq : Finset.univ.filter (fun x ↦ zdgDivisor n x = d) = {u} := by
      refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by simp [hsing])).symm
      rw [Finset.mem_singleton] at hx
      rw [hx]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
    have hcell_eq : zdgCellVec n d = Pi.single u 1 := by
      ext x
      have hx_iff : zdgDivisor n x = d ↔ x = u := by
        have hm := Finset.ext_iff.mp hS_eq x
        simpa using hm
      by_cases hxu : x = u
      · subst hxu; simp [zdgCellVec_apply, hu]
      · have hnot : zdgDivisor n x ≠ d := fun h ↦ hxu (hx_iff.mp h)
        simp [zdgCellVec_apply, hnot, hxu]
    rw [hsing, hcell_eq] at hproj
    simp only [Nat.cast_one, inv_one, one_smul, sub_self] at hproj
    exact fun hmem ↦ ((G.mem_eigenvalueSupport_iff u 0).mp hmem) hproj

end SupportExclusions

/-! ### 4. Example `n = 18`: No Periodicity and No Proper Fractional Revival -/

section ExampleEighteen

private noncomputable def upsilonEighteenMat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun
    | (0 : Fin 4), 1 | 1, 0 => Real.sqrt 6
    | 1, 2 | 2, 1 => Real.sqrt 2
    | 2, 2 => 1
    | 2, 3 | 3, 2 => 2
    | _, _ => 0

private noncomputable def polyEighteen : ℝ[X] :=
  Polynomial.X ^ 4 - Polynomial.X ^ 3 - 12 * Polynomial.X ^ 2 + 6 * Polynomial.X + 24

private noncomputable def polyEighteenInt : ℤ[X] :=
  Polynomial.X ^ 4 - Polynomial.X ^ 3 - 12 * Polynomial.X ^ 2 + 6 * Polynomial.X + 24

private noncomputable def polyEighteenRat : ℚ[X] :=
  Polynomial.X ^ 4 - Polynomial.X ^ 3 - 12 * Polynomial.X ^ 2 + 6 * Polynomial.X + 24

private lemma polyEighteen_eq_map_rat :
    polyEighteen = polyEighteenRat.map (algebraMap ℚ ℝ) := by
  simp [polyEighteen, polyEighteenRat]

private lemma polyEighteenRat_eq_map_int :
    polyEighteenRat = polyEighteenInt.map (Int.castRingHom ℚ) := by
  simp [polyEighteenRat, polyEighteenInt]

private lemma isHermitian_upsilonEighteenMat : upsilonEighteenMat.IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upsilonEighteenMat]

private lemma charpoly_upsilonEighteenMat :
    upsilonEighteenMat.charpoly = polyEighteen := by
  have hsa10 : (1 : Fin 4).succAbove 0 = 0 := by decide
  have hsa11 : (1 : Fin 4).succAbove 1 = 2 := by decide
  have hsa12 : (1 : Fin 4).succAbove 2 = 3 := by decide
  have hs6 : Polynomial.C (Real.sqrt 6) * Polynomial.C (Real.sqrt 6) = (6 : ℝ[X]) := by
    rw [← Polynomial.C_mul, Real.mul_self_sqrt (by norm_num), map_ofNat]
  have hs2 : Polynomial.C (Real.sqrt 2) * Polynomial.C (Real.sqrt 2) = (2 : ℝ[X]) := by
    rw [← Polynomial.C_mul, Real.mul_self_sqrt (by norm_num), map_ofNat]
  have hdet : upsilonEighteenMat.charpoly =
      Polynomial.X *
          (Polynomial.X * (Polynomial.X - 1) * Polynomial.X -
            Polynomial.C 2 * Polynomial.X * Polynomial.C 2 -
            Polynomial.C (Real.sqrt 2) * Polynomial.C (Real.sqrt 2) * Polynomial.X) +
        Polynomial.C (Real.sqrt 6) *
          (-(Polynomial.C (Real.sqrt 6) * (Polynomial.X - 1) * Polynomial.X) +
            Polynomial.C (Real.sqrt 6) * Polynomial.C 2 * Polynomial.C 2) := by
    rw [Matrix.charpoly, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, hsa10, hsa11, hsa12, Matrix.det_fin_three,
      Matrix.submatrix_apply, Matrix.charmatrix_apply, upsilonEighteenMat]
  calc upsilonEighteenMat.charpoly
      = Polynomial.X *
          (Polynomial.X * (Polynomial.X - 1) * Polynomial.X -
            Polynomial.C 2 * Polynomial.X * Polynomial.C 2 -
            (Polynomial.C (Real.sqrt 2) * Polynomial.C (Real.sqrt 2)) * Polynomial.X) -
        (Polynomial.C (Real.sqrt 6) * Polynomial.C (Real.sqrt 6)) *
          ((Polynomial.X - 1) * Polynomial.X - Polynomial.C 2 * Polynomial.C 2) := by
        rw [hdet]; ring
    _ = Polynomial.X *
          (Polynomial.X * (Polynomial.X - 1) * Polynomial.X -
            Polynomial.C 2 * Polynomial.X * Polynomial.C 2 - 2 * Polynomial.X) -
        6 * ((Polynomial.X - 1) * Polynomial.X - Polynomial.C 2 * Polynomial.C 2) := by
        rw [hs2, hs6]
    _ = polyEighteen := by
        have hc2 : Polynomial.C (2 : ℝ) = (2 : ℝ[X]) := map_ofNat Polynomial.C 2
        rw [hc2]
        simp [polyEighteen]; ring

private lemma charpoly_upsilonSymQuotMatrix_eighteen :
    (upsilonSymQuotMatrix 18).charpoly = polyEighteen := by
  have hre : upsilonEighteenMat =
      Matrix.reindex div18Ordering.symm div18Ordering.symm (upsilonSymQuotMatrix 18) :=
    upsilonSymQuotMatrix_eighteen.symm
  rw [← charpoly_upsilonEighteenMat, hre, Matrix.charpoly_reindex]

private lemma not_isRoot_neg_one_upsilonSymQuotMatrix_eighteen :
    ¬ (upsilonSymQuotMatrix 18).charpoly.IsRoot (-1) := by
  rw [Polynomial.IsRoot, charpoly_upsilonSymQuotMatrix_eighteen, polyEighteen]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat]
  norm_num

private lemma polyEighteen_eval_zero_ne : polyEighteen.eval 0 ≠ 0 := by
  simp only [polyEighteen, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
  norm_num

private lemma eigenvalues_upsilonEighteenMat_mem_support (i : Fin 4)
    (u : Ring.nonZeroZeroDivisors (ZMod 18)) :
    isHermitian_upsilonEighteenMat.eigenvalues i ∈
      (SimpleGraph.zeroDivisorGraph (ZMod 18)).eigenvalueSupport u := by
  let hM := isHermitian_upsilonEighteenMat
  set lam : ℝ := hM.eigenvalues i
  let y : Fin 4 → ℝ := ⇑(hM.eigenvectorBasis i)
  have hy_ne : y ≠ 0 := by
    intro h0
    have hnorm := hM.eigenvectorBasis.orthonormal.1 i
    have hzero : hM.eigenvectorBasis i = 0 := by
      ext j; exact congrFun h0 j
    rw [hzero, norm_zero] at hnorm
    norm_num at hnorm
  have hy_eig : upsilonEighteenMat *ᵥ y = lam • y :=
    hM.mulVec_eigenvectorBasis i
  have hroot : polyEighteen.eval lam = 0 := by
    rw [← charpoly_upsilonEighteenMat, hM.charpoly_eq, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [lam])
  have hlam_ne : lam ≠ 0 := fun h0 ↦ polyEighteen_eval_zero_ne (h0 ▸ hroot)
  have hr0 : Real.sqrt 6 * y 1 = lam * y 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, upsilonEighteenMat] using congrFun hy_eig 0
  have hr1 : Real.sqrt 6 * y 0 + Real.sqrt 2 * y 2 = lam * y 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, upsilonEighteenMat] using congrFun hy_eig 1
  have hr2 : Real.sqrt 2 * y 1 + y 2 + 2 * y 3 = lam * y 2 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, upsilonEighteenMat] using congrFun hy_eig 2
  have hr3 : 2 * y 2 = lam * y 3 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, upsilonEighteenMat] using congrFun hy_eig 3
  have hs6_ne : Real.sqrt 6 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hy3_ne : y 3 ≠ 0 := by
    intro h3
    rw [h3, mul_zero] at hr2 hr3
    have h2 : y 2 = 0 := by linarith
    rw [h2, mul_zero] at hr1 hr2
    have h1 : y 1 = 0 := (mul_eq_zero.mp (by simpa using hr2)).resolve_left hs2_ne
    rw [h1, mul_zero, add_zero] at hr1
    have h0 : y 0 = 0 := (mul_eq_zero.mp hr1).resolve_left hs6_ne
    apply hy_ne
    ext j; fin_cases j <;> simp [h0, h1, h2, h3]
  have hy2_ne : y 2 ≠ 0 := by
    intro h2
    rw [h2, mul_zero] at hr3
    exact hy3_ne ((mul_eq_zero.mp hr3.symm).resolve_left hlam_ne)
  have hy1_ne : y 1 ≠ 0 := by
    intro h1
    rw [h1, mul_zero] at hr0 hr1
    have h0 : y 0 = 0 := (mul_eq_zero.mp hr0.symm).resolve_left hlam_ne
    rw [h0, mul_zero, zero_add] at hr1
    exact hy2_ne ((mul_eq_zero.mp hr1).resolve_left hs2_ne)
  have hy0_ne : y 0 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hr0
    exact hy1_ne ((mul_eq_zero.mp hr0).resolve_left hs6_ne)
  have hy_all : ∀ j : Fin 4, y j ≠ 0 := fun j ↦ by
    fin_cases j <;> assumption
  let w : properDivisorsFinset 18 → ℝ := fun d ↦ y (div18Ordering.symm d)
  have hw_eig : upsilonSymQuotMatrix 18 *ᵥ w = lam • w := by
    ext d
    have hre : upsilonEighteenMat =
        Matrix.reindex div18Ordering.symm div18Ordering.symm (upsilonSymQuotMatrix 18) :=
      upsilonSymQuotMatrix_eighteen.symm
    have hrow := congrFun hy_eig (div18Ordering.symm d)
    rw [hre] at hrow
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Equiv.symm_symm,
      Pi.smul_apply, smul_eq_mul, w] at hrow ⊢
    rw [← Equiv.sum_comp div18Ordering]
    simpa using hrow
  let G := SimpleGraph.zeroDivisorGraph (ZMod 18)
  let x : Ring.nonZeroZeroDivisors (ZMod 18) → ℝ :=
    normPartitionCharMatrix (zdgDivisor 18) *ᵥ w
  have hx_eig : G.adjMatrix ℝ *ᵥ x = lam • x := by
    dsimp only [x]
    rw [Matrix.mulVec_mulVec w,
      adjMatrix_mul_normPartitionCharMatrix_of_isEquitablePartition
        (zdgDivisor_surjective 18) (isEquitablePartition_zdgDivisor 18),
      ← upsilonSymQuotMatrix_eq_symmetrizedEquitableQuotient 18,
      ← Matrix.mulVec_mulVec w, hw_eig, Matrix.mulVec_smul]
  have hxu : x u ≠ 0 := by
    have hval : x u =
        (Real.sqrt ((Finset.univ.filter (fun z ↦ zdgDivisor 18 z = zdgDivisor 18 u)).card : ℝ))⁻¹ *
          w (zdgDivisor 18 u) := by
      simp only [x, Matrix.mulVec, dotProduct, normPartitionCharMatrix_apply]
      rw [Finset.sum_eq_single (zdgDivisor 18 u)]
      · simp
      · intro j _ hju; simp [Ne.symm hju]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hval]
    refine mul_ne_zero (inv_ne_zero (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr
      (cellCard_pos (rfl : zdgDivisor 18 u = zdgDivisor 18 u))))) ?_
    exact hy_all _
  have hx_fix : G.spectralProj lam *ᵥ x = x := G.spectralProj_mulVec_eq_self hx_eig
  by_contra hnot
  have hzero : G.spectralProj lam *ᵥ Pi.single u 1 = 0 :=
    not_ne_iff.mp ((G.mem_eigenvalueSupport_iff u lam).not.mp hnot)
  have hdot :=
    calc x u = x ⬝ᵥ Pi.single u (1 : ℝ) := by simp
      _ = (G.spectralProj lam *ᵥ x) ⬝ᵥ Pi.single u 1 := by rw [hx_fix]
      _ = Pi.single u (1 : ℝ) ⬝ᵥ (G.spectralProj lam *ᵥ x) := dotProduct_comm _ _
      _ = (Pi.single u (1 : ℝ) ᵥ* G.spectralProj lam) ⬝ᵥ x :=
            Matrix.dotProduct_mulVec _ _ _
      _ = (Pi.single u (1 : ℝ) ᵥ* (G.spectralProj lam)ᵀ) ⬝ᵥ x := by
            rw [G.spectralProj_transpose]
      _ = (G.spectralProj lam *ᵥ Pi.single u 1) ⬝ᵥ x := by
            rw [Matrix.vecMul_transpose]
      _ = 0 := by rw [hzero, zero_dotProduct]
  exact hxu hdot

private lemma exists_root_in_Ioo_of_eval_sign {a b : ℝ} (hab : a ≤ b)
    (ha : polyEighteen.eval a ≠ 0) (hb : polyEighteen.eval b ≠ 0)
    (hsign : polyEighteen.eval a * polyEighteen.eval b < 0) :
    ∃ i : Fin 4, isHermitian_upsilonEighteenMat.eigenvalues i ∈ Set.Ioo a b := by
  have hcont : ContinuousOn (fun x : ℝ ↦ polyEighteen.eval x) (Set.Icc a b) := by
    simp only [polyEighteen, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
    fun_prop
  have hex : ∃ r ∈ Set.Icc a b, polyEighteen.eval r = 0 := by
    by_cases hle : polyEighteen.eval a ≤ polyEighteen.eval b
    · have ha_neg : polyEighteen.eval a < 0 := by nlinarith
      have hb_pos : 0 < polyEighteen.eval b := by nlinarith
      exact intermediate_value_Icc hab hcont ⟨le_of_lt ha_neg, le_of_lt hb_pos⟩
    · push Not at hle
      have hb_neg : polyEighteen.eval b < 0 := by nlinarith
      have ha_pos : 0 < polyEighteen.eval a := by nlinarith
      exact intermediate_value_Icc' hab hcont ⟨le_of_lt hb_neg, le_of_lt ha_pos⟩
  obtain ⟨r, hrIcc, hr0⟩ := hex
  have hrIoo : r ∈ Set.Ioo a b := by
    refine ⟨lt_of_le_of_ne hrIcc.1 fun h ↦ ha (h ▸ hr0),
      lt_of_le_of_ne hrIcc.2 fun h ↦ hb (h ▸ hr0)⟩
  rw [← charpoly_upsilonEighteenMat, isHermitian_upsilonEighteenMat.charpoly_eq,
    Polynomial.eval_prod] at hr0
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hr0
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero,
    RCLike.ofReal_real_eq_id, id_eq] at hi
  exact ⟨i, hi ▸ hrIoo⟩

private lemma eigenvalues_upsilonEighteenMat_injective :
    Function.Injective isHermitian_upsilonEighteenMat.eigenvalues := by
  have hev_m3 : polyEighteen.eval (-3) = 6 := by
    simp [polyEighteen]; norm_num
  have hev_m2 : polyEighteen.eval (-2) = -12 := by
    simp [polyEighteen]; norm_num
  have hev_m1 : polyEighteen.eval (-1) = 8 := by
    simp [polyEighteen]; norm_num
  have hev_2 : polyEighteen.eval 2 = -4 := by
    simp [polyEighteen]; norm_num
  have hev_4 : polyEighteen.eval 4 = 48 := by
    simp [polyEighteen]; norm_num
  obtain ⟨i0, hi0⟩ := exists_root_in_Ioo_of_eval_sign (by norm_num : (-3 : ℝ) ≤ -2)
    (by rw [hev_m3]; norm_num) (by rw [hev_m2]; norm_num) (by rw [hev_m3, hev_m2]; norm_num)
  obtain ⟨i1, hi1⟩ := exists_root_in_Ioo_of_eval_sign (by norm_num : (-2 : ℝ) ≤ -1)
    (by rw [hev_m2]; norm_num) (by rw [hev_m1]; norm_num) (by rw [hev_m2, hev_m1]; norm_num)
  obtain ⟨i2, hi2⟩ := exists_root_in_Ioo_of_eval_sign (by norm_num : (-1 : ℝ) ≤ 2)
    (by rw [hev_m1]; norm_num) (by rw [hev_2]; norm_num) (by rw [hev_m1, hev_2]; norm_num)
  obtain ⟨i3, hi3⟩ := exists_root_in_Ioo_of_eval_sign (by norm_num : (2 : ℝ) ≤ 4)
    (by rw [hev_2]; norm_num) (by rw [hev_4]; norm_num) (by rw [hev_2, hev_4]; norm_num)
  have hne01 : i0 ≠ i1 := fun h ↦ by have := h ▸ hi0.2; linarith [hi1.1]
  have hne02 : i0 ≠ i2 := fun h ↦ by have := h ▸ hi0.2; linarith [hi2.1]
  have hne03 : i0 ≠ i3 := fun h ↦ by have := h ▸ hi0.2; linarith [hi3.1]
  have hne12 : i1 ≠ i2 := fun h ↦ by have := h ▸ hi1.2; linarith [hi2.1]
  have hne13 : i1 ≠ i3 := fun h ↦ by have := h ▸ hi1.2; linarith [hi3.1]
  have hne23 : i2 ≠ i3 := fun h ↦ by have := h ▸ hi2.2; linarith [hi3.1]
  have hnot23 : i2 ∉ ({i3} : Finset (Fin 4)) := Finset.notMem_singleton.mpr hne23
  have hnot123 : i1 ∉ ({i2, i3} : Finset (Fin 4)) := by
    rw [Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨hne12, hne13⟩
  have hnot0123 : i0 ∉ ({i1, i2, i3} : Finset (Fin 4)) := by
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]; push Not
    exact ⟨hne01, hne02, hne03⟩
  have huniv : ({i0, i1, i2, i3} : Finset (Fin 4)) = Finset.univ := by
    refine Finset.eq_univ_of_card ({i0, i1, i2, i3} : Finset (Fin 4)) ?_
    rw [Finset.card_insert_of_notMem hnot0123, Finset.card_insert_of_notMem hnot123,
      Finset.card_insert_of_notMem hnot23, Finset.card_singleton i3, Fintype.card_fin]
  intro a b hab
  have ha : a ∈ ({i0, i1, i2, i3} : Finset (Fin 4)) := huniv ▸ Finset.mem_univ a
  have hb : b ∈ ({i0, i1, i2, i3} : Finset (Fin 4)) := huniv ▸ Finset.mem_univ b
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    first | rfl | exfalso; linarith [hi0.1, hi0.2, hi1.1, hi1.2, hi2.1, hi2.2, hi3.1, hi3.2]

private lemma polyEighteenRat_no_root (q : ℚ) : polyEighteenRat.eval q ≠ 0 := by
  intro hq
  have hmonic : polyEighteenInt.Monic := by
    simp only [polyEighteenInt, Polynomial.Monic, Polynomial.leadingCoeff]
    have hdeg : (Polynomial.X ^ 4 - Polynomial.X ^ 3 - 12 * Polynomial.X ^ 2 +
        6 * Polynomial.X + 24 : ℤ[X]).natDegree = 4 := by compute_degree!
    rw [hdeg]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have haeval : Polynomial.aeval q polyEighteenInt = 0 := by
    rw [polyEighteenRat_eq_map_int] at hq
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact hq
  obtain ⟨k, hk⟩ := _root_.isInteger_of_is_root_of_monic (A := ℤ) hmonic haeval
  have hk_eval : ((polyEighteenInt.eval k : ℤ) : ℚ) = 0 := by
    rw [← hk, polyEighteenRat_eq_map_int] at hq
    simpa [polyEighteenInt] using hq
  have hk_int : polyEighteenInt.eval k = 0 := Int.cast_eq_zero.mp hk_eval
  simp only [polyEighteenInt, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat] at hk_int
  have hdvd : k ∣ 24 := ⟨-(k ^ 3 - k ^ 2 - 12 * k + 6), by linear_combination hk_int⟩
  have hle : k.natAbs ≤ 24 := Int.natAbs_le_of_dvd_ne_zero hdvd (by norm_num)
  have hbounds : -24 ≤ k ∧ k ≤ 24 := by
    rcases le_total 0 k with hk0 | hk0
    · have habs : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk0; omega
    · have habs : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos hk0; omega
  rcases hbounds with ⟨hlo, hhi⟩
  interval_cases k <;> omega

private lemma polyEighteenRat_no_quadratic_divisor (Q : ℚ[X]) (hQ_monic : Q.Monic)
    (hQ_deg : Q.natDegree = 2) : ¬ Q ∣ polyEighteenRat := by
  rintro ⟨R, hR⟩
  have hR_monic : R.Monic := by
    have h18_monic : polyEighteenRat.Monic := by
      simp only [polyEighteenRat, Polynomial.Monic, Polynomial.leadingCoeff]
      have hdeg : (Polynomial.X ^ 4 - Polynomial.X ^ 3 - 12 * Polynomial.X ^ 2 +
          6 * Polynomial.X + 24 : ℚ[X]).natDegree = 4 := by compute_degree!
      rw [hdeg]
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
    have hlead := congrArg Polynomial.leadingCoeff hR
    rw [Polynomial.leadingCoeff_mul, hQ_monic.leadingCoeff, one_mul,
      h18_monic.leadingCoeff] at hlead
    exact hlead.symm
  have hR_deg : R.natDegree = 2 := by
    have hmul := congrArg Polynomial.natDegree hR
    rw [Polynomial.natDegree_mul hQ_monic.ne_zero hR_monic.ne_zero, hQ_deg] at hmul
    have hdeg18 : polyEighteenRat.natDegree = 4 := by
      simp only [polyEighteenRat]; compute_degree!
    omega
  let a1 : ℚ := Q.coeff 1
  let a0 : ℚ := Q.coeff 0
  let b1 : ℚ := R.coeff 1
  let b0 : ℚ := R.coeff 0
  have hQ_form : Q = Polynomial.X ^ 2 + Polynomial.C a1 * Polynomial.X + Polynomial.C a0 := by
    ext n
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | rfl | hn3
    · simp [a0, Polynomial.coeff_X_pow]
    · simp [a1, Polynomial.coeff_X_pow]
    · have hc2 : Q.coeff 2 = 1 := hQ_deg ▸ hQ_monic.leadingCoeff
      simp [hc2, Polynomial.coeff_X_pow]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < n)]
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
        show n ≠ 2 by omega, show 1 ≠ n by omega, show n ≠ 0 by omega]
  have hR_form : R = Polynomial.X ^ 2 + Polynomial.C b1 * Polynomial.X + Polynomial.C b0 := by
    ext n
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | rfl | hn3
    · simp [b0, Polynomial.coeff_X_pow]
    · simp [b1, Polynomial.coeff_X_pow]
    · have hc2 : R.coeff 2 = 1 := hR_deg ▸ hR_monic.leadingCoeff
      simp [hc2, Polynomial.coeff_X_pow]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < n)]
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
        show n ≠ 2 by omega, show 1 ≠ n by omega, show n ≠ 0 by omega]
  have hprod :
      (Polynomial.X ^ 2 + Polynomial.C a1 * Polynomial.X + Polynomial.C a0) *
        (Polynomial.X ^ 2 + Polynomial.C b1 * Polynomial.X + Polynomial.C b0) =
      Polynomial.X ^ 4 + Polynomial.C (a1 + b1) * Polynomial.X ^ 3 +
        Polynomial.C (a0 + a1 * b1 + b0) * Polynomial.X ^ 2 +
        Polynomial.C (a1 * b0 + a0 * b1) * Polynomial.X + Polynomial.C (a0 * b0) := by
    simp only [Polynomial.C_add, Polynomial.C_mul]; ring
  rw [hQ_form, hR_form, hprod] at hR
  have hc0 := congrArg (fun p : ℚ[X] ↦ p.coeff 0) hR
  have hc1 := congrArg (fun p : ℚ[X] ↦ p.coeff 1) hR
  have hc2 := congrArg (fun p : ℚ[X] ↦ p.coeff 2) hR
  have hc3 := congrArg (fun p : ℚ[X] ↦ p.coeff 3) hR
  simp only [polyEighteenRat, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_X] at hc0 hc1 hc2 hc3
  norm_num at hc0 hc1 hc2 hc3
  have hb1 : b1 = -1 - a1 := by linarith
  have hb0 : b0 = -12 - a0 + a1 + a1 ^ 2 := by linear_combination -hc2 - a1 * hb1
  have hlin_a0 : a0 * (2 * a1 + 1) = a1 ^ 3 + a1 ^ 2 - 12 * a1 - 6 := by
    linear_combination hc1 + a1 * hb0 + a0 * hb1
  have hlin_b0 : b0 * (2 * a1 + 1) = a1 ^ 3 + 2 * a1 ^ 2 - 11 * a1 - 6 := by
    linear_combination (2 * a1 + 1) * hb0 - hlin_a0
  have hres :
      (a1 ^ 3 + a1 ^ 2 - 12 * a1 - 6) * (a1 ^ 3 + 2 * a1 ^ 2 - 11 * a1 - 6) -
        24 * (2 * a1 + 1) ^ 2 = 0 := by
    linear_combination -(2 * a1 + 1) ^ 2 * hc0 - b0 * (2 * a1 + 1) * hlin_a0 -
      (a1 ^ 3 + a1 ^ 2 - 12 * a1 - 6) * hlin_b0
  let P6 : ℤ[X] :=
    (Polynomial.X ^ 3 + Polynomial.X ^ 2 - 12 * Polynomial.X - 6) *
      (Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 - 11 * Polynomial.X - 6) -
    24 * (2 * Polynomial.X + 1) ^ 2
  have hP6_monic : P6.Monic := by
    have hP6_eq : P6 = Polynomial.X ^ 6 + 3 * Polynomial.X ^ 5 - 21 * Polynomial.X ^ 4 -
        47 * Polynomial.X ^ 3 + 18 * Polynomial.X ^ 2 + 42 * Polynomial.X + 12 := by
      simp only [P6]; ring
    rw [hP6_eq]
    simp only [Polynomial.Monic, Polynomial.leadingCoeff]
    have hdeg : (Polynomial.X ^ 6 + 3 * Polynomial.X ^ 5 - 21 * Polynomial.X ^ 4 -
        47 * Polynomial.X ^ 3 + 18 * Polynomial.X ^ 2 + 42 * Polynomial.X + 12 : ℤ[X]).natDegree =
        6 := by compute_degree!
    rw [hdeg]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have ha1_root : Polynomial.aeval a1 P6 = 0 := by
    simp only [P6, map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X]
    exact hres
  obtain ⟨k, hk⟩ := _root_.isInteger_of_is_root_of_monic (A := ℤ) hP6_monic ha1_root
  rw [← hk] at hres
  simp only [eq_intCast] at hres
  have hk_int : (k ^ 3 + k ^ 2 - 12 * k - 6) * (k ^ 3 + 2 * k ^ 2 - 11 * k - 6) -
      24 * (2 * k + 1) ^ 2 = 0 := by
    exact_mod_cast hres
  have hdvd12 : k ∣ 12 := ⟨-(k ^ 5 + 3 * k ^ 4 - 21 * k ^ 3 - 47 * k ^ 2 + 18 * k + 42), by
    linear_combination hk_int⟩
  have hle : k.natAbs ≤ 12 := Int.natAbs_le_of_dvd_ne_zero hdvd12 (by norm_num)
  have hbounds : -12 ≤ k ∧ k ≤ 12 := by
    rcases le_total 0 k with hk0 | hk0
    · have habs : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk0; omega
    · have habs : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos hk0; omega
  rcases hbounds with ⟨hlo, hhi⟩
  interval_cases k <;> omega

private lemma not_forall_exp_eq_eigenvalues_eighteen {τ : ℝ} (hτ : 0 < τ)
    (halign : ∀ i j : Fin 4,
      Complex.exp (Complex.I * (τ : ℂ) * (isHermitian_upsilonEighteenMat.eigenvalues i : ℂ)) =
        Complex.exp (Complex.I * (τ : ℂ) * (isHermitian_upsilonEighteenMat.eigenvalues j : ℂ))) :
    False := by
  let r := isHermitian_upsilonEighteenMat.eigenvalues
  have hr_inj := eigenvalues_upsilonEighteenMat_injective
  have hpoly : polyEighteen =
      Polynomial.X ^ 4 - Polynomial.C (r 0 + r 1 + r 2 + r 3) * Polynomial.X ^ 3 +
        Polynomial.C (r 0 * r 1 + r 0 * r 2 + r 0 * r 3 + r 1 * r 2 + r 1 * r 3 + r 2 * r 3) *
          Polynomial.X ^ 2 -
        Polynomial.C (r 0 * r 1 * r 2 + r 0 * r 1 * r 3 + r 0 * r 2 * r 3 + r 1 * r 2 * r 3) *
          Polynomial.X +
        Polynomial.C (r 0 * r 1 * r 2 * r 3) := by
    rw [← charpoly_upsilonEighteenMat, isHermitian_upsilonEighteenMat.charpoly_eq,
      Fin.prod_univ_four]
    simp only [map_add, map_mul]
    change (Polynomial.X - Polynomial.C (r 0)) * (Polynomial.X - Polynomial.C (r 1)) *
      (Polynomial.X - Polynomial.C (r 2)) * (Polynomial.X - Polynomial.C (r 3)) = _
    ring
  have hc3 := congrArg (fun p : ℝ[X] ↦ p.coeff 3) hpoly
  have hc2 := congrArg (fun p : ℝ[X] ↦ p.coeff 2) hpoly
  simp only [polyEighteen, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_X] at hc3 hc2
  norm_num at hc3 hc2
  have hsum1 : r 0 + r 1 + r 2 + r 3 = 1 := by linarith
  have hsum2 : r 0 * r 1 + r 0 * r 2 + r 0 * r 3 + r 1 * r 2 + r 1 * r 3 + r 2 * r 3 = -12 := by
    linarith
  have hsum_sq : r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 + r 3 ^ 2 = 25 := by
    linear_combination (r 0 + r 1 + r 2 + r 3 + 1) * hsum1 - 2 * hsum2
  set del : ℝ := r 1 - r 0
  have hdel_ne : del ≠ 0 := sub_ne_zero.mpr (hr_inj.ne (by decide : (1 : Fin 4) ≠ 0))
  have hrat : ∀ i : Fin 4, ∃ q : ℚ, r i - r 0 = (q : ℝ) * del := by
    intro i
    have hexp_i : Complex.exp (Complex.I * (τ : ℂ) * ((r i - r 0 : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * (τ : ℂ) * ((r i - r 0 : ℝ) : ℂ) =
          Complex.I * (τ : ℂ) * (r i : ℂ) - Complex.I * (τ : ℂ) * (r 0 : ℂ) by push_cast; ring,
        Complex.exp_sub, halign i 0, div_self (Complex.exp_ne_zero _)]
    have hexp_1 : Complex.exp (Complex.I * (τ : ℂ) * (del : ℂ)) = 1 := by
      simpa [del] using (by
        rw [show Complex.I * (τ : ℂ) * ((r 1 - r 0 : ℝ) : ℂ) =
            Complex.I * (τ : ℂ) * (r 1 : ℂ) - Complex.I * (τ : ℂ) * (r 0 : ℂ) by push_cast; ring,
          Complex.exp_sub, halign 1 0, div_self (Complex.exp_ne_zero _)] :
          Complex.exp (Complex.I * (τ : ℂ) * ((r 1 - r 0 : ℝ) : ℂ)) = 1)
    obtain ⟨mi, hmi⟩ := Complex.exp_eq_one_iff.mp hexp_i
    obtain ⟨m1, hm1⟩ := Complex.exp_eq_one_iff.mp hexp_1
    have hri_real : τ * (r i - r 0) = (mi : ℝ) * (2 * Real.pi) := by
      simpa [mul_assoc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using
        congrArg Complex.im hmi
    have hdel_real : τ * del = (m1 : ℝ) * (2 * Real.pi) := by
      simpa [mul_assoc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using
        congrArg Complex.im hm1
    have hτ_ne : τ ≠ 0 := ne_of_gt hτ
    have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hm1_ne : (m1 : ℝ) ≠ 0 := fun h0 ↦ hdel_ne
      ((mul_eq_zero.mp (by rw [hdel_real, h0, zero_mul] : τ * del = 0)).resolve_left hτ_ne)
    refine ⟨(mi : ℚ) / (m1 : ℚ), ?_⟩
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff hm1_ne, ← mul_right_inj' hpi_ne, ← mul_right_inj' hτ_ne]
    calc τ * (2 * Real.pi * ((r i - r 0) * (m1 : ℝ)))
        = (τ * (r i - r 0)) * (m1 : ℝ) * (2 * Real.pi) := by ring
      _ = ((mi : ℝ) * (2 * Real.pi)) * (m1 : ℝ) * (2 * Real.pi) := by rw [hri_real]
      _ = (mi : ℝ) * ((m1 : ℝ) * (2 * Real.pi)) * (2 * Real.pi) := by ring
      _ = (mi : ℝ) * (τ * del) * (2 * Real.pi) := by rw [← hdel_real]
      _ = τ * (2 * Real.pi * ((mi : ℝ) * del)) := by ring
  obtain ⟨q2, hq2⟩ := hrat 2
  obtain ⟨q3, hq3⟩ := hrat 3
  let b0 : ℚ := -(1 + q2 + q3) / 4
  let b1 : ℚ := 1 + b0
  let b2 : ℚ := q2 + b0
  let b3 : ℚ := q3 + b0
  have hr0_eq : r 0 = ((1 / 4 : ℚ) : ℝ) + (b0 : ℝ) * del := by
    have h := hsum1
    have hr1 : r 1 = r 0 + del := by simp [del]
    have hr2 : r 2 = r 0 + (q2 : ℝ) * del := by linarith
    have hr3 : r 3 = r 0 + (q3 : ℝ) * del := by linarith
    rw [hr1, hr2, hr3] at h
    dsimp only [b0]
    push_cast
    linarith
  have hr1_eq : r 1 = ((1 / 4 : ℚ) : ℝ) + (b1 : ℝ) * del := by
    dsimp only [b1]; push_cast; linarith [show r 1 = r 0 + del by simp [del], hr0_eq]
  have hr2_eq : r 2 = ((1 / 4 : ℚ) : ℝ) + (b2 : ℝ) * del := by
    dsimp only [b2]; push_cast; linarith [hq2, hr0_eq]
  have hr3_eq : r 3 = ((1 / 4 : ℚ) : ℝ) + (b3 : ℝ) * del := by
    dsimp only [b3]; push_cast; linarith [hq3, hr0_eq]
  let B : ℚ := b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2
  let C : ℚ := (b0 + b1 + b2 + b3) / 2
  let A : ℚ := 1 / 4 - 25
  have hB_pos : 0 < B := by
    have hb1_sub : b1 - b0 = 1 := by dsimp only [b1]; ring
    have hsq0 := sq_nonneg b0
    have hsq1 := sq_nonneg b1
    have hsq2 := sq_nonneg b2
    have hsq3 := sq_nonneg b3
    have h01 : 0 < b0 ^ 2 + b1 ^ 2 := by nlinarith
    dsimp only [B]; linarith
  have hquad_del : (B : ℝ) * del ^ 2 + (C : ℝ) * del + (A : ℝ) = 0 := by
    have h := hsum_sq
    rw [hr0_eq, hr1_eq, hr2_eq, hr3_eq] at h
    dsimp only [B, C, A]
    push_cast
    linarith
  let u : ℚ := -A / B
  let v : ℚ := -C / B
  have hdel_sq : del ^ 2 = (v : ℝ) * del + (u : ℝ) := by
    dsimp only [u, v]
    push_cast
    have hB_ne : (B : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hB_pos
    rw [div_mul_eq_mul_div, ← add_div, eq_div_iff hB_ne]
    linarith
  let Q : ℚ[X] := Polynomial.X ^ 2 - Polynomial.C v * Polynomial.X - Polynomial.C u
  have hQ_monic : Q.Monic := by
    simp only [Q, Polynomial.Monic, Polynomial.leadingCoeff]
    have hdeg :
        (Polynomial.X ^ 2 - Polynomial.C v * Polynomial.X - Polynomial.C u : ℚ[X]).natDegree =
          2 := by
      compute_degree!
    rw [hdeg]
    simp [Polynomial.coeff_X_pow]
  have hQ_deg : Q.natDegree = 2 := by
    simp only [Q]; compute_degree!
  let L : ℚ[X] := Polynomial.C (1 / 4 : ℚ) + Polynomial.C b0 * Polynomial.X
  let Pcomp : ℚ[X] := polyEighteenRat.comp L
  let Rem : ℚ[X] := Pcomp %ₘ Q
  have hRem_deg : Rem.degree < Q.degree := Polynomial.degree_modByMonic_lt Pcomp hQ_monic
  have hQ_eval : Polynomial.aeval del Q = 0 := by
    simp only [Q, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    change del ^ 2 - (v : ℝ) * del - (u : ℝ) = 0
    linarith
  have hRem_eval : Polynomial.aeval del Rem = 0 := by
    have hdiv := Polynomial.modByMonic_add_div Pcomp Q
    have hev := congrArg (Polynomial.aeval del) hdiv
    rw [map_add, map_mul, hQ_eval, zero_mul, add_zero] at hev
    rw [hev]
    have hL_eval : Polynomial.aeval del L = r 0 := by
      simp only [L, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change ((1 / 4 : ℚ) : ℝ) + (b0 : ℝ) * del = r 0
      exact hr0_eq.symm
    have hp_eval : Polynomial.aeval del Pcomp = polyEighteen.eval (r 0) := by
      dsimp only [Pcomp]
      rw [Polynomial.aeval_comp, hL_eval, polyEighteen_eq_map_rat, Polynomial.aeval_def,
        Polynomial.eval₂_eq_eval_map]
    rw [hp_eval, ← charpoly_upsilonEighteenMat, isHermitian_upsilonEighteenMat.charpoly_eq,
      Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [r])
  let c0 : ℚ := Rem.coeff 0
  let c1 : ℚ := Rem.coeff 1
  have hRem_form : Rem = Polynomial.C c0 + Polynomial.C c1 * Polynomial.X := by
    ext n
    rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn2
    · simp [c0]
    · simp [c1]
    · have hlt : Rem.natDegree < 2 := by
        by_cases hRem0 : Rem = 0
        · rw [hRem0]; simp
        · have hdegQ : Q.degree = (2 : ℕ) := by
            rw [← hQ_deg]; exact Polynomial.degree_eq_natDegree hQ_monic.ne_zero
          rw [Polynomial.degree_eq_natDegree hRem0, hdegQ] at hRem_deg
          exact WithBot.coe_lt_coe.mp hRem_deg
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Rem.natDegree < n)]
      simp [Polynomial.coeff_C, Polynomial.coeff_X, show 1 ≠ n by omega, show n ≠ 0 by omega]
  have hlin : (c0 : ℝ) + (c1 : ℝ) * del = 0 := by
    have h := hRem_eval
    rw [hRem_form] at h
    simpa [Polynomial.aeval_C, Polynomial.aeval_X] using h
  by_cases hc1 : c1 = 0
  · have hc0 : c0 = 0 := by
      rw [hc1, Rat.cast_zero, zero_mul, add_zero, Rat.cast_eq_zero] at hlin
      exact hlin
    have hRem0 : Rem = 0 := by rw [hRem_form, hc0, hc1]; simp
    have hQ_dvd : Q ∣ Pcomp := (Polynomial.modByMonic_eq_zero_iff_dvd hQ_monic).mp hRem0
    have hb0_ne : b0 ≠ 0 := by
      intro hb0
      have hr0_rat : r 0 = ((1 / 4 : ℚ) : ℝ) := by rw [hr0_eq, hb0]; simp
      have hroot : polyEighteen.eval (r 0) = 0 := by
        rw [← charpoly_upsilonEighteenMat, isHermitian_upsilonEighteenMat.charpoly_eq,
          Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [r])
      have hrat_root : ((polyEighteenRat.eval (1 / 4) : ℚ) : ℝ) = 0 := by
        rw [hr0_rat, polyEighteen_eq_map_rat] at hroot
        simpa [polyEighteenRat] using hroot
      exact polyEighteenRat_no_root (1 / 4) (Rat.cast_eq_zero.mp hrat_root)
    let Linv : ℚ[X] := Polynomial.C (b0⁻¹ * (-1 / 4 : ℚ)) + Polynomial.C b0⁻¹ * Polynomial.X
    have hL_comp : L.comp Linv = Polynomial.X := by
      dsimp only [L, Linv]
      rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.C_comp,
        Polynomial.X_comp]
      calc Polynomial.C (1 / 4 : ℚ) +
              Polynomial.C b0 *
                (Polynomial.C (b0⁻¹ * (-1 / 4 : ℚ)) + Polynomial.C b0⁻¹ * Polynomial.X)
          = Polynomial.C (1 / 4 + b0 * (b0⁻¹ * (-1 / 4 : ℚ))) +
              Polynomial.C (b0 * b0⁻¹) * Polynomial.X := by
            simp only [Polynomial.C_add, Polynomial.C_mul]; ring
        _ = Polynomial.X := by
            rw [show (1 / 4 : ℚ) + b0 * (b0⁻¹ * (-1 / 4 : ℚ)) = 0 by field_simp [hb0_ne]; ring,
              mul_inv_cancel₀ hb0_ne, map_zero, map_one, zero_add, one_mul]
    have hdvd_comp : Q.comp Linv ∣ polyEighteenRat := by
      obtain ⟨W, hW⟩ := hQ_dvd
      refine ⟨W.comp Linv, ?_⟩
      have hcomp := congrArg (fun p : ℚ[X] ↦ p.comp Linv) hW
      dsimp only [Pcomp] at hcomp
      rw [Polynomial.comp_assoc, hL_comp, Polynomial.comp_X, Polynomial.mul_comp] at hcomp
      exact hcomp
    let Q1 : ℚ[X] := Polynomial.C (b0 ^ 2) * (Q.comp Linv)
    have hQ1_eq : Q1 = Polynomial.X ^ 2 -
        Polynomial.C (2 * (1 / 4 : ℚ) + v * b0) * Polynomial.X +
        Polynomial.C ((1 / 4 : ℚ) ^ 2 + v * (1 / 4 : ℚ) * b0 - u * b0 ^ 2) := by
      have hQ1_expand : Q1 =
          -(Polynomial.C b0 ^ 2 * Polynomial.C (b0⁻¹ * (-1 / 4)) * Polynomial.C v) -
            Polynomial.C b0 ^ 2 * Polynomial.C b0⁻¹ * Polynomial.X * Polynomial.C v +
          Polynomial.C b0 ^ 2 * Polynomial.C (b0⁻¹ * (-1 / 4)) * Polynomial.C b0⁻¹ *
            Polynomial.X * 2 +
          Polynomial.C b0 ^ 2 * Polynomial.C (b0⁻¹ * (-1 / 4)) ^ 2 +
          Polynomial.C b0 ^ 2 * Polynomial.C b0⁻¹ ^ 2 * Polynomial.X ^ 2 -
          Polynomial.C b0 ^ 2 * Polynomial.C u := by
        dsimp only [Q1, Q, Linv]
        simp only [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
          Polynomial.mul_comp, Polynomial.C_comp, Polynomial.C_pow]
        ring
      have hterm2 :
          Polynomial.C b0 ^ 2 * Polynomial.C b0⁻¹ ^ 2 * Polynomial.X ^ 2 = Polynomial.X ^ 2 := by
        rw [← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_mul,
          show b0 ^ 2 * b0⁻¹ ^ 2 = 1 by field_simp [hb0_ne], map_one, one_mul]
      have hterm1 :
          -(Polynomial.C b0 ^ 2 * Polynomial.C b0⁻¹ * Polynomial.X * Polynomial.C v) +
            Polynomial.C b0 ^ 2 * Polynomial.C (b0⁻¹ * (-1 / 4)) * Polynomial.C b0⁻¹ *
              Polynomial.X * 2 =
          -(Polynomial.C (2 * (1 / 4 : ℚ) + v * b0) * Polynomial.X) := by
        have h1 : Polynomial.C b0 ^ 2 * Polynomial.C b0⁻¹ * Polynomial.X * Polynomial.C v =
            Polynomial.C (b0 ^ 2 * b0⁻¹ * v) * Polynomial.X := by
          rw [← Polynomial.C_pow, mul_right_comm _ Polynomial.X, ← Polynomial.C_mul,
            ← Polynomial.C_mul]
        have h2 :
            Polynomial.C b0 ^ 2 * Polynomial.C (b0⁻¹ * (-1 / 4)) * Polynomial.C b0⁻¹ *
              Polynomial.X * 2 =
            Polynomial.C (2 * b0 ^ 2 * (b0⁻¹ * (-1 / 4)) * b0⁻¹) * Polynomial.X := by
          rw [← Polynomial.C_pow, ← Polynomial.C_mul, ← Polynomial.C_mul,
            mul_comm _ (2 : ℚ[X]), ← mul_assoc (2 : ℚ[X]), ← map_ofNat Polynomial.C 2,
            ← Polynomial.C_mul]
          congr 2; ring
        rw [h1, h2]
        calc -(Polynomial.C (b0 ^ 2 * b0⁻¹ * v) * Polynomial.X) +
              Polynomial.C (2 * b0 ^ 2 * (b0⁻¹ * (-1 / 4)) * b0⁻¹) * Polynomial.X
            = -(Polynomial.C (b0 ^ 2 * b0⁻¹ * v -
                2 * b0 ^ 2 * (b0⁻¹ * (-1 / 4)) * b0⁻¹) * Polynomial.X) := by
              simp only [Polynomial.C_sub]; ring
          _ = -(Polynomial.C (2 * (1 / 4 : ℚ) + v * b0) * Polynomial.X) := by
              rw [show b0 ^ 2 * b0⁻¹ * v - 2 * b0 ^ 2 * (b0⁻¹ * (-1 / 4)) * b0⁻¹ =
                2 * (1 / 4 : ℚ) + v * b0 by field_simp [hb0_ne]; ring]
      have hterm0 :
          -(Polynomial.C b0 ^ 2 * Polynomial.C (b0⁻¹ * (-1 / 4)) * Polynomial.C v) +
            Polynomial.C b0 ^ 2 * Polynomial.C (b0⁻¹ * (-1 / 4)) ^ 2 -
            Polynomial.C b0 ^ 2 * Polynomial.C u =
          Polynomial.C ((1 / 4 : ℚ) ^ 2 + v * (1 / 4 : ℚ) * b0 - u * b0 ^ 2) := by
        simp only [← Polynomial.C_pow, ← Polynomial.C_mul, ← Polynomial.C_sub, ← Polynomial.C_add,
          ← Polynomial.C_neg]
        congr 1
        field_simp [hb0_ne]; ring
      rw [hQ1_expand]
      calc -(Polynomial.C b0 ^ 2 * Polynomial.C (b0⁻¹ * (-1 / 4)) * Polynomial.C v) -
              Polynomial.C b0 ^ 2 * Polynomial.C b0⁻¹ * Polynomial.X * Polynomial.C v +
            Polynomial.C b0 ^ 2 * Polynomial.C (b0⁻¹ * (-1 / 4)) * Polynomial.C b0⁻¹ *
              Polynomial.X * 2 +
            Polynomial.C b0 ^ 2 * Polynomial.C (b0⁻¹ * (-1 / 4)) ^ 2 +
            Polynomial.C b0 ^ 2 * Polynomial.C b0⁻¹ ^ 2 * Polynomial.X ^ 2 -
            Polynomial.C b0 ^ 2 * Polynomial.C u
          = (Polynomial.C b0 ^ 2 * Polynomial.C b0⁻¹ ^ 2 * Polynomial.X ^ 2) +
              (-(Polynomial.C b0 ^ 2 * Polynomial.C b0⁻¹ * Polynomial.X * Polynomial.C v) +
                Polynomial.C b0 ^ 2 * Polynomial.C (b0⁻¹ * (-1 / 4)) * Polynomial.C b0⁻¹ *
                  Polynomial.X * 2) +
              (-(Polynomial.C b0 ^ 2 * Polynomial.C (b0⁻¹ * (-1 / 4)) * Polynomial.C v) +
                Polynomial.C b0 ^ 2 * Polynomial.C (b0⁻¹ * (-1 / 4)) ^ 2 -
                Polynomial.C b0 ^ 2 * Polynomial.C u) := by ring
        _ = Polynomial.X ^ 2 - Polynomial.C (2 * (1 / 4 : ℚ) + v * b0) * Polynomial.X +
              Polynomial.C ((1 / 4 : ℚ) ^ 2 + v * (1 / 4 : ℚ) * b0 - u * b0 ^ 2) := by
            rw [hterm2, hterm1, hterm0]; ring
    have hQ1_deg : Q1.natDegree = 2 := by
      rw [hQ1_eq]; compute_degree!
    have hQ1_monic : Q1.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hQ1_deg, hQ1_eq,
        Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      norm_num
    have hQ1_dvd : Q1 ∣ polyEighteenRat := by
      obtain ⟨W, hW⟩ := hdvd_comp
      refine ⟨Polynomial.C (1 / b0 ^ 2) * W, ?_⟩
      dsimp only [Q1]
      rw [← mul_assoc, mul_right_comm (Polynomial.C (b0 ^ 2)), ← Polynomial.C_mul,
        mul_one_div_cancel (pow_ne_zero 2 hb0_ne), map_one, one_mul, hW]
    exact polyEighteenRat_no_quadratic_divisor Q1 hQ1_monic hQ1_deg hQ1_dvd
  · have hdel_rat : del = ((-c0 / c1 : ℚ) : ℝ) := by
      have hc1_ne : (c1 : ℝ) ≠ 0 := by exact_mod_cast hc1
      push_cast
      rw [eq_div_iff hc1_ne]
      linarith
    have hr0_rat : r 0 = ((1 / 4 + b0 * (-c0 / c1) : ℚ) : ℝ) := by
      rw [hr0_eq, hdel_rat]; push_cast; ring
    have hroot : polyEighteen.eval (r 0) = 0 := by
      rw [← charpoly_upsilonEighteenMat, isHermitian_upsilonEighteenMat.charpoly_eq,
        Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [r])
    have hrat_root : ((polyEighteenRat.eval (1 / 4 + b0 * (-c0 / c1)) : ℚ) : ℝ) = 0 := by
      rw [hr0_rat, polyEighteen_eq_map_rat] at hroot
      simpa [polyEighteenRat] using hroot
    exact polyEighteenRat_no_root (1 / 4 + b0 * (-c0 / c1)) (Rat.cast_eq_zero.mp hrat_root)

/-- **Example (`main.tex` lines 1013–1021, `n = 18`)**: no vertex of `Γ(ℤ_18)` is periodic at
any positive time. -/
theorem not_isPeriodicAt_zeroDivisorGraph_eighteen :
    ∀ u : Ring.nonZeroZeroDivisors (ZMod 18),
      ¬ ∃ τ : ℝ, (SimpleGraph.zeroDivisorGraph (ZMod 18)).IsPeriodicAt u τ := by
  let G := SimpleGraph.zeroDivisorGraph (ZMod 18)
  intro u ⟨τ, hper⟩
  have hτ : 0 < τ := ((G.isPeriodicAt_def u τ).mp hper).1
  refine not_forall_exp_eq_eigenvalues_eighteen hτ fun i j ↦ ?_
  have hexp := hper.exp_sub_eq_one
    (eigenvalues_upsilonEighteenMat_mem_support i u)
    (eigenvalues_upsilonEighteenMat_mem_support j u)
  rw [show Complex.I * (τ : ℂ) * ((isHermitian_upsilonEighteenMat.eigenvalues i -
      isHermitian_upsilonEighteenMat.eigenvalues j : ℝ) : ℂ) =
      Complex.I * (τ : ℂ) * (isHermitian_upsilonEighteenMat.eigenvalues i : ℂ) -
        Complex.I * (τ : ℂ) * (isHermitian_upsilonEighteenMat.eigenvalues j : ℂ) by
    push_cast; ring, Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)] at hexp
  exact hexp

/-- **Example (`main.tex` lines 1013–1021, `n = 18`)**: `Γ(ℤ_18)` does not admit proper
fractional revival between any two vertices. -/
theorem not_hasProperFractionalRevival_zeroDivisorGraph_eighteen :
    ∀ u v : Ring.nonZeroZeroDivisors (ZMod 18),
      ¬ HasProperFractionalRevival (SimpleGraph.zeroDivisorGraph (ZMod 18)) u v := by
  let G := SimpleGraph.zeroDivisorGraph (ZMod 18)
  have hp18 : properDivisorsFinset 18 = {2, 3, 6, 9} := by decide
  have hcell_twins : ∀ x : Ring.nonZeroZeroDivisors (ZMod 18),
      (zdgDivisor 18 x).1 ≠ 9 → ∃ y : Ring.nonZeroZeroDivisors (ZMod 18), AreTwins G x y := by
    intro x hx9
    let S := Finset.univ.filter (fun z ↦ zdgDivisor 18 z = zdgDivisor 18 x)
    have hcard : 2 ≤ S.card := by
      rw [card_filter_zdgDivisor_eq]
      have hd18 : (zdgDivisor 18 x).1 ∈ ({2, 3, 6, 9} : Finset ℕ) := by
        rw [← hp18]
        exact (zdgDivisor 18 x).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd18
      rcases hd18 with h | h | h | h
      · rw [h]; decide
      · rw [h]; decide
      · rw [h]; decide
      · exact absurd h hx9
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hxa : zdgDivisor 18 x = zdgDivisor 18 a := (Finset.mem_filter.mp ha).2.symm
    have hxb : zdgDivisor 18 x = zdgDivisor 18 b := (Finset.mem_filter.mp hb).2.symm
    by_cases hxa_eq : x = a
    · subst hxa_eq
      exact ⟨b, hab, (forall_adj_iff_gcd_eq x b).mpr (congrArg Subtype.val hxb)⟩
    · exact ⟨a, hxa_eq, (forall_adj_iff_gcd_eq x a).mpr (congrArg Subtype.val hxa)⟩
  intro u v hfr
  have hsame : zdgDivisor 18 u = zdgDivisor 18 v := by
    by_contra hdiff
    by_cases hu9 : (zdgDivisor 18 u).1 = 9
    · have hv9 : (zdgDivisor 18 v).1 ≠ 9 := fun h ↦ hdiff (Subtype.ext (hu9.trans h.symm))
      obtain ⟨w, hvw⟩ := hcell_twins v hv9
      have hu_not : u ∉ ({v, w} : Set (Ring.nonZeroZeroDivisors (ZMod 18))) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (h | h)
        · exact hdiff (congrArg (zdgDivisor 18) h)
        · have hv_eq_w : zdgDivisor 18 v = zdgDivisor 18 w :=
            Subtype.ext ((forall_adj_iff_gcd_eq v w).mp hvw.2)
          exact hv9
            ((congrArg Subtype.val (hv_eq_w.trans (congrArg (zdgDivisor 18) h.symm))).trans hu9)
      exact not_hasProperFractionalRevival_of_areTwins_notMem hvw hu_not hfr.symm
    · obtain ⟨w, huw⟩ := hcell_twins u hu9
      have hv_not : v ∉ ({u, w} : Set (Ring.nonZeroZeroDivisors (ZMod 18))) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (h | h)
        · exact hdiff (congrArg (zdgDivisor 18) h.symm)
        · have hu_eq_w : zdgDivisor 18 u = zdgDivisor 18 w :=
            Subtype.ext ((forall_adj_iff_gcd_eq u w).mp huw.2)
          exact hdiff (hu_eq_w.trans (congrArg (zdgDivisor 18) h.symm))
      exact not_hasProperFractionalRevival_of_areTwins_notMem huw hv_not hfr
  have htwins : AreTwins G u v :=
    ⟨hfr.ne, (forall_adj_iff_gcd_eq u v).mpr (congrArg Subtype.val hsame)⟩
  have hsc : G.AreStronglyCospectral u v :=
    areStronglyCospectral_of_areTwins_of_hasProperFractionalRevival htwins hfr
  obtain ⟨α, β, τ, hfrAt, _⟩ := hfr
  have hτ : 0 < τ := ((hasFractionalRevivalAt_iff G u v α β τ).mp hfrAt).2.1
  have halign := (hasFractionalRevivalBetweenAt_iff_forall_exp_eq htwins hsc hτ).mp
    ⟨α, β, hfrAt⟩
  have hmem_plus : ∀ i : Fin 4,
      isHermitian_upsilonEighteenMat.eigenvalues i ∈ strongCospectralPlusSupport G u v := by
    intro i
    rw [strongCospectralPlusSupport_eq_erase_twinEigenvalue htwins hsc, Finset.mem_erase]
    refine ⟨?_, eigenvalues_upsilonEighteenMat_mem_support i u⟩
    intro heq
    have hroot : polyEighteen.eval (twinEigenvalue G u v) = 0 := by
      rw [← charpoly_upsilonEighteenMat, isHermitian_upsilonEighteenMat.charpoly_eq,
        Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [heq])
    simp only [twinEigenvalue_def] at hroot
    split_ifs at hroot
    · exact not_isRoot_neg_one_upsilonSymQuotMatrix_eighteen
        (by rwa [Polynomial.IsRoot, charpoly_upsilonSymQuotMatrix_eighteen])
    · exact polyEighteen_eval_zero_ne hroot
  exact not_forall_exp_eq_eigenvalues_eighteen hτ fun i j ↦
    halign _ (hmem_plus i) _ (hmem_plus j)

end ExampleEighteen

end Papers.arxiv_2605_00518
