module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Kafando, Jean Kaboré, Ibrahim
   Nonkané, "Differential Operators on $G(r,n)$-Invariant Functions", arXiv:2608.18139,
   https://arxiv.org/abs/2608.18139. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18139.MainTheorem
public import Papers.arxiv_2608_18139.SymmetricOperatorsGrn

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Lagrange

/-!
# Explicit Examples for $n = 2$ and $n = 3$ and Three-Point Divided Differences

Formalizes Section 6.2 of `arXiv:2608.18139` under standard Lean axioms: explicit coordinates
$E_k, U_k$ and operators $\mathcal{D}_d$ for $n = 2, 3$, direct verification of
$\mathcal{D}_j U_k = \delta_{jk}$ via `deltaOp`, the $n = 2$ chain-rule formulas (including
$r = 1$), and the three-point divided-difference identity via Lagrange interpolation.

## Main declarations

- $n = 2$: `grnEsymm_two_one`, `grnEsymm_two_two`, `grnDualCoord_two_one`, `grnDualCoord_two_two`,
  `eval_grnDualCoord_two_one`, `eval_grnDualCoord_two_two`, `grnSymmDiffOp_two_one`,
  `grnSymmDiffOp_two_two`, `deltaOp_two_grnDualCoord_one`, `deltaOp_two_grnDualCoord_two`,
  `symmDiffOp_two_direct`, `grnSymmDiffOp_two_grnDualCoord`, `chainRule_two_grnDualCoord`,
  `chainRule_two_one`.
- $n = 3$ & divided differences: `sum_cube_eq_three_mul_of_sum_eq_zero`,
  `grnEsymm_three_one`, `grnEsymm_three_two`, `grnEsymm_three_three`, `grnDualCoord_three_one`,
  `grnDualCoord_three_two`, `grnDualCoord_three_three`, `eval_grnDualCoord_three_one`,
  `eval_grnDualCoord_three_two`, `eval_grnDualCoord_three_three`, `grnSymmDiffOp_three_one`,
  `grnSymmDiffOp_three_two`, `grnSymmDiffOp_three_three`, `deltaOp_three_grnDualCoord_one`,
  `deltaOp_three_grnDualCoord_two`, `deltaOp_three_grnDualCoord_three`, `lem_divdiff`,
  `symmDiffOp_three_direct`, `grnSymmDiffOp_three_grnDualCoord`.

## Source correspondence

- `manuscript.tex` (`arXiv:2608.18139`, Section 6.2):
  - Explicit $n = 2$ coordinates and chain rule: `grnEsymm_two_one`–`chainRule_two_one`.
  - `\label{lem:divdiff}`: `lem_divdiff`.
  - Explicit $n = 3$ coordinates and direct verification of $\mathcal{D}_j U_k = \delta_{jk}$:
    `grnEsymm_three_one`–`grnSymmDiffOp_three_grnDualCoord`.
-/

@[expose] public section

namespace Papers.arxiv_2608_18139

section Helpers

private def partTwo : (2 : ℕ).Partition := ⟨{2}, by simp, by simp⟩
private def partOneOne : (2 : ℕ).Partition := ⟨{1, 1}, by simp, by simp⟩
private def partThree : (3 : ℕ).Partition := ⟨{3}, by simp, by simp⟩
private def partTwoOne : (3 : ℕ).Partition := ⟨{2, 1}, by simp, by simp⟩
private def partOneOneOne : (3 : ℕ).Partition := ⟨{1, 1, 1}, by simp, by simp⟩

private lemma part_ne {k : ℕ} {a b : k.Partition} (h : a.parts.card ≠ b.parts.card) : a ≠ b :=
  fun e ↦ h (congrArg (fun l : k.Partition ↦ l.parts.card) e)

private lemma multiset_rep_one (m : Multiset ℕ) (k : ℕ) (h1 : ∀ x ∈ m, x = 1) (hs : m.sum = k) :
    m = Multiset.replicate k 1 :=
  Multiset.eq_replicate.mpr ⟨by
    have hm := congrArg Multiset.sum (Multiset.eq_replicate_card.mpr h1)
    simpa [hs] using hm.symm, h1⟩

private lemma part_eq_sing {k : ℕ} (lam mu : k.Partition) (hmu : mu.parts = {k})
    (hk : k ∈ lam.parts) : lam = mu := by
  ext1; have hs := congrArg Multiset.sum (Multiset.cons_erase hk)
  rw [Multiset.sum_cons, lam.parts_sum] at hs
  have h0 : lam.parts.erase k = 0 := Multiset.eq_zero_of_forall_notMem fun x hx ↦ by
    have := lam.parts_pos (Multiset.mem_of_mem_erase hx); have := Multiset.le_sum_of_mem hx; omega
  rw [← Multiset.cons_erase hk, h0, hmu]; rfl

private lemma univ_partition_two :
    (Finset.univ : Finset (2 : ℕ).Partition) = {partTwo, partOneOne} := by
  ext lam; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  by_cases h2 : 2 ∈ lam.parts
  · exact Or.inl (part_eq_sing lam partTwo rfl h2)
  · right; ext1; exact multiset_rep_one lam.parts 2 (fun x hx ↦ by
      have := lam.parts_pos hx; have := lam.le_of_mem_parts hx
      have : x ≠ 2 := fun e ↦ h2 (e ▸ hx); omega) lam.parts_sum

private lemma univ_partition_three :
    (Finset.univ : Finset (3 : ℕ).Partition) = {partThree, partTwoOne, partOneOneOne} := by
  ext lam; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  by_cases h3 : 3 ∈ lam.parts
  · exact Or.inl (part_eq_sing lam partThree rfl h3)
  · by_cases h2 : 2 ∈ lam.parts
    · right; left; ext1; have hs := congrArg Multiset.sum (Multiset.cons_erase h2)
      rw [Multiset.sum_cons, lam.parts_sum] at hs
      rw [← Multiset.cons_erase h2, multiset_rep_one (lam.parts.erase 2) 1 (fun x hx ↦ by
        have := lam.parts_pos (Multiset.mem_of_mem_erase hx)
        have := Multiset.le_sum_of_mem hx; omega) (by omega)]; rfl
    · right; right; ext1; exact multiset_rep_one lam.parts 3 (fun x hx ↦ by
        have := lam.parts_pos hx; have := lam.le_of_mem_parts hx
        have : x ≠ 3 := fun e ↦ h3 (e ▸ hx); have : x ≠ 2 := fun e ↦ h2 (e ▸ hx); omega)
        lam.parts_sum

private lemma dualCoeff_two (R : Type*) [Field R] [CharZero R] (p : (2 : ℕ).Partition) :
    dualCoeff 2 R p = ((-1 : R) ^ (p.parts.card - 1)) * ((p.parts.card - 1).factorial : R) /
      (((p.parts.count 1).factorial : R) * ((p.parts.count 2).factorial : R)) := by
  rw [dualCoeff_def, show Finset.Icc 1 2 = {1, 2} by decide, Finset.prod_pair (by decide)]; ring

private lemma dualCoeff_three (R : Type*) [Field R] [CharZero R] (p : (3 : ℕ).Partition) :
    dualCoeff 3 R p = ((-1 : R) ^ (p.parts.card - 1)) * ((p.parts.card - 1).factorial : R) /
      (((p.parts.count 1).factorial : R) * ((p.parts.count 2).factorial : R) *
        ((p.parts.count 3).factorial : R)) := by
  rw [dualCoeff_def, show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.prod_insert (by decide),
    Finset.prod_pair (by decide)]; ring

private lemma eq_of_smul_eq {R M : Type*} [Field R] [MulAction R M] {c : R} (hc : c ≠ 0)
    {x y : M} (h : c • x = c • y) : x = y := by
  have h1 := congrArg (c⁻¹ • ·) h
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul, smul_smul, inv_mul_cancel₀ hc, one_smul] at h1

private lemma grnNormEsymm_eq (n : ℕ) (R : Type*) [Field R] (r h : ℕ) (hh : h ≤ n) :
    grnNormEsymm n R r h = (((n - h).factorial : R) / (n.factorial : R)) • grnEsymm n R r h := by
  rw [grnNormEsymm_def, normEsymm_of_le n R hh, map_smul, ← grnEsymm_def]

private lemma grnNormEsymmPart_sing {n k : ℕ} (R : Type*) [Field R] (r a : ℕ) (ha : a ≤ n)
    (lam : k.Partition) (hp : lam.parts = {a}) : grnNormEsymmPart n R r lam =
      (((n - a).factorial : R) / (n.factorial : R)) • grnEsymm n R r a := by
  rw [grnNormEsymmPart_def, normEsymmPart_def, hp, Multiset.map_singleton,
    Multiset.prod_singleton, ← grnNormEsymm_def, grnNormEsymm_eq n R r a ha]

private lemma grnNormEsymmPart_pair {n k : ℕ} (R : Type*) [Field R] (r a b : ℕ) (ha : a ≤ n)
    (hb : b ≤ n) (lam : k.Partition) (hp : lam.parts = {a, b}) : grnNormEsymmPart n R r lam =
      ((((n - a).factorial : R) / (n.factorial : R)) *
        (((n - b).factorial : R) / (n.factorial : R))) •
        (grnEsymm n R r a * grnEsymm n R r b) := by
  rw [grnNormEsymmPart_def, normEsymmPart_def, hp, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, map_mul,
    ← grnNormEsymm_def, ← grnNormEsymm_def, grnNormEsymm_eq n R r a ha,
    grnNormEsymm_eq n R r b hb, smul_mul_assoc, mul_smul_comm, smul_smul]

private lemma eval_pderiv_X_pow {n : ℕ} (x : Fin n → ℂ) (i j : Fin n) (r : ℕ) :
    MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.X j ^ r : MvPolynomial (Fin n) ℂ)) =
      if j = i then (r : ℂ) * x i ^ (r - 1) else 0 := by
  rw [MvPolynomial.pderiv_pow]; split_ifs with hji
  · subst hji; simp
  · simp [MvPolynomial.pderiv_X_of_ne hji]

private lemma mul_pow_pred_ne_zero {n r : ℕ} (hr : 1 ≤ r) {x : Fin n → ℂ}
    (hx : x ∈ regularDomain n) (i : Fin n) : (r : ℂ) * x i ^ (r - 1) ≠ 0 :=
  mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ (hx i))

private lemma deltaOp_mvPoly {n r : ℕ} (i : Fin n) (p : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    deltaOp r i (fun z ↦ MvPolynomial.eval z p) x =
      ((r : ℂ) * x i ^ (r - 1))⁻¹ * MvPolynomial.eval x (MvPolynomial.pderiv i p) := by
  rw [deltaOp_def, partialDeriv_eval]

private lemma partialDeriv_comp {n m : ℕ} (i : Fin n) {u : (Fin n → ℂ) → (Fin m → ℂ)}
    {Φ : (Fin m → ℂ) → ℂ} {x₀ : Fin n → ℂ}
    (hu : ∀ j : Fin m, DifferentiableAt ℂ (fun x ↦ u x j) x₀)
    (hΦ : DifferentiableAt ℂ Φ (u x₀)) : partialDeriv i (fun x ↦ Φ (u x)) x₀ =
      ∑ j : Fin m, partialDeriv j Φ (u x₀) * partialDeriv i (fun x ↦ u x j) x₀ := by
  classical
  have hc := hΦ.hasFDerivAt.comp x₀ (hasFDerivAt_pi.mpr fun j ↦ (hu j).hasFDerivAt)
  let v := ContinuousLinearMap.pi (fun j ↦ fderiv ℂ (fun x ↦ u x j) x₀) (Pi.single i 1)
  have hv : v = ∑ j : Fin m, v j • Pi.single j (1 : ℂ) := by
    ext l; simp [Finset.sum_apply, Pi.single_apply]
  change partialDeriv i (Φ ∘ u) x₀ = _
  rw [partialDeriv_eq_fderiv i hc.differentiableAt, hc.fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℂ Φ (u x₀) v = _; conv_lhs => rw [hv]
  rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm, partialDeriv_eq_fderiv j hΦ,
    partialDeriv_eq_fderiv i (hu j)]; simp [v]

private lemma diffAt_eval_mvPoly {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    DifferentiableAt ℂ (fun z ↦ MvPolynomial.eval z p) x := by
  induction p using MvPolynomial.induction_on with
  | C _ => simp [differentiableAt_const]
  | add _ _ hp hq => simpa only [map_add] using DifferentiableAt.fun_add hp hq
  | mul_X _ i hp => simpa only [map_mul, MvPolynomial.eval_X] using
      DifferentiableAt.fun_mul hp (differentiableAt_apply i x)

end Helpers

section TwoVariables

/-- Explicit formula $E_1(x_0, x_1) = x_0^r + x_1^r$ for $n = 2$. -/
theorem grnEsymm_two_one (R : Type*) [CommSemiring R] (r : ℕ) :
    grnEsymm 2 R r 1 = MvPolynomial.X 0 ^ r + MvPolynomial.X 1 ^ r := by
  rw [grnEsymm_def, MvPolynomial.esymm_one, Fin.sum_univ_two, map_add, powSubst_X, powSubst_X]

/-- Explicit formula $E_2(x_0, x_1) = x_0^r x_1^r$ for $n = 2$. -/
theorem grnEsymm_two_two (R : Type*) [CommSemiring R] (r : ℕ) :
    grnEsymm 2 R r 2 = MvPolynomial.X 0 ^ r * MvPolynomial.X 1 ^ r := by
  rw [grnEsymm_def, ← esymmSubset_univ, esymmSubset_def,
    show (Finset.univ : Finset (Fin 2)).powersetCard 2 = {{0, 1}} by decide,
    Finset.sum_singleton, Finset.prod_pair (by decide), map_mul, powSubst_X, powSubst_X]

/-- Explicit formula $U_1(x_0, x_1) = \frac{1}{2}(x_0^r + x_1^r)$ for $n = 2$. -/
theorem grnDualCoord_two_one (R : Type*) [Field R] [CharZero R] (r : ℕ) :
    grnDualCoord 2 1 r R = ((2 : R)⁻¹) • (MvPolynomial.X 0 ^ r + MvPolynomial.X 1 ^ r) := by
  rw [grnDualCoord_one r R (by decide), Fin.sum_univ_two]; norm_num

/-- Explicit formula $U_2(x_0, x_1) = -\frac{1}{8}(x_0^r - x_1^r)^2$ for $n = 2$. -/
theorem grnDualCoord_two_two (R : Type*) [Field R] [CharZero R] (r : ℕ) :
    grnDualCoord 2 2 r R = (-(8 : R)⁻¹) • (MvPolynomial.X 0 ^ r - MvPolynomial.X 1 ^ r) ^ 2 := by
  apply eq_of_smul_eq (by norm_num : (8 : R) ≠ 0)
  rw [grnDualCoord_def, univ_partition_two, Finset.sum_pair (part_ne (by decide)), dualCoeff_two,
    dualCoeff_two, grnNormEsymmPart_sing (n := 2) R r 2 le_rfl partTwo rfl,
    grnNormEsymmPart_pair (n := 2) R r 1 1 (by decide) (by decide) partOneOne rfl,
    grnEsymm_two_one, grnEsymm_two_two]
  simp_rw [smul_add, smul_smul]
  norm_num [partTwo, partOneOne, Multiset.insert_eq_cons, Nat.factorial]
  simp only [MvPolynomial.smul_eq_C_mul, map_ofNat]; ring

/-- Evaluation of $U_1(x)$ at $x \in \mathbb{C}^2$: $U_1(x) = \frac{x_0^r + x_1^r}{2}$. -/
theorem eval_grnDualCoord_two_one (r : ℕ) (x : Fin 2 → ℂ) :
    MvPolynomial.eval x (grnDualCoord 2 1 r ℂ) = (x 0 ^ r + x 1 ^ r) / 2 := by
  rw [grnDualCoord_two_one, MvPolynomial.smul_eq_C_mul]; simp; ring

/-- Evaluation of $U_2(x)$ at $x \in \mathbb{C}^2$: $U_2(x) = -\frac{(x_0^r - x_1^r)^2}{8}$. -/
theorem eval_grnDualCoord_two_two (r : ℕ) (x : Fin 2 → ℂ) :
    MvPolynomial.eval x (grnDualCoord 2 2 r ℂ) = -(x 0 ^ r - x 1 ^ r) ^ 2 / 8 := by
  rw [grnDualCoord_two_two, MvPolynomial.smul_eq_C_mul]; simp; ring

/-- Explicit $n = 2$ formula $\mathcal{D}_1 = \Delta_0 + \Delta_1$. -/
theorem grnSymmDiffOp_two_one (r : ℕ) (φ : (Fin 2 → ℂ) → ℂ) (x : Fin 2 → ℂ) :
    grnSymmDiffOp 1 r φ x = deltaOp r 0 φ x + deltaOp r 1 φ x := by
  rw [grnSymmDiffOp_one, Fin.sum_univ_two]

/-- Explicit $n = 2$ formula
$\mathcal{D}_2 \phi(x) = 2\left(\frac{\Delta_0 \phi(x)}{x_1^r - x_0^r} +
\frac{\Delta_1 \phi(x)}{x_0^r - x_1^r}\right)$. -/
theorem grnSymmDiffOp_two_two (r : ℕ) (φ : (Fin 2 → ℂ) → ℂ) (x : Fin 2 → ℂ) :
    grnSymmDiffOp 2 r φ x =
      2 * (deltaOp r 0 φ x / (x 1 ^ r - x 0 ^ r) + deltaOp r 1 φ x / (x 0 ^ r - x 1 ^ r)) := by
  rw [grnSymmDiffOp_def, show (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} by
    decide, Finset.sum_singleton, grnDiffOp_def, Fin.sum_univ_two,
    show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide,
    show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide]; norm_num

/-- Direct computation of $\Delta_i U_1(x) = 1/2$ for $n = 2$, $r \ge 1$, and $x \in \Omega$. -/
theorem deltaOp_two_grnDualCoord_one {r : ℕ} (hr : 1 ≤ r) (i : Fin 2) {x : Fin 2 → ℂ}
    (hx : x ∈ regularDomain 2) :
    deltaOp r i (fun z ↦ MvPolynomial.eval z (grnDualCoord 2 1 r ℂ)) x = 1 / 2 := by
  rw [deltaOp_mvPoly i _ x, grnDualCoord_two_one, MvPolynomial.smul_eq_C_mul,
    MvPolynomial.pderiv_C_mul, map_add, map_mul, MvPolynomial.eval_C, map_add,
    eval_pderiv_X_pow, eval_pderiv_X_pow]
  fin_cases i <;> simp <;> field_simp [Nat.cast_ne_zero.mpr (by omega : r ≠ 0), hx 0, hx 1]

/-- Direct computation of $\Delta_0 U_2(x) = -(x_0^r - x_1^r)/4$ and
$\Delta_1 U_2(x) = (x_0^r - x_1^r)/4$ for $n = 2$, $r \ge 1$, and $x \in \Omega$. -/
theorem deltaOp_two_grnDualCoord_two {r : ℕ} (hr : 1 ≤ r) {x : Fin 2 → ℂ}
    (hx : x ∈ regularDomain 2) :
    deltaOp r 0 (fun z ↦ MvPolynomial.eval z (grnDualCoord 2 2 r ℂ)) x = -(x 0 ^ r - x 1 ^ r) / 4 ∧
      deltaOp r 1 (fun z ↦ MvPolynomial.eval z (grnDualCoord 2 2 r ℂ)) x =
        (x 0 ^ r - x 1 ^ r) / 4 := by
  refine ⟨?_, ?_⟩ <;> (
    rw [deltaOp_mvPoly _ _ x, grnDualCoord_two_two, MvPolynomial.smul_eq_C_mul,
      MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow, map_sub]
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat, map_mul, MvPolynomial.eval_C,
      map_ofNat, map_sub, map_pow, MvPolynomial.eval_X, eval_pderiv_X_pow]
    simp; field_simp [Nat.cast_ne_zero.mpr (by omega : r ≠ 0), hx 0, hx 1]; ring)

/-- Direct verification of $\mathcal{D}_j U_k(x) = \delta_{jk}$ ($1 \le j, k \le 2$) for $n = 2$,
$r \ge 1$, and $x \in \Omega'$ via `deltaOp`. -/
theorem symmDiffOp_two_direct {r : ℕ} (hr : 1 ≤ r) {x : Fin 2 → ℂ}
    (hx : x ∈ distinctPowDomain 2 r) :
    grnSymmDiffOp 1 r (fun z ↦ MvPolynomial.eval z (grnDualCoord 2 1 r ℂ)) x = 1 ∧
      grnSymmDiffOp 1 r (fun z ↦ MvPolynomial.eval z (grnDualCoord 2 2 r ℂ)) x = 0 ∧
      grnSymmDiffOp 2 r (fun z ↦ MvPolynomial.eval z (grnDualCoord 2 1 r ℂ)) x = 0 ∧
      grnSymmDiffOp 2 r (fun z ↦ MvPolynomial.eval z (grnDualCoord 2 2 r ℂ)) x = 1 := by
  have hd10 := deltaOp_two_grnDualCoord_one hr 0 hx.1
  have hd11 := deltaOp_two_grnDualCoord_one hr 1 hx.1
  obtain ⟨hd20, hd21⟩ := deltaOp_two_grnDualCoord_two hr hx.1
  have h01 : x 0 ^ r - x 1 ^ r ≠ 0 := sub_ne_zero.mpr (hx.2 0 1 (by decide))
  have h10 : x 1 ^ r - x 0 ^ r ≠ 0 := sub_ne_zero.mpr (hx.2 1 0 (by decide))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [grnSymmDiffOp_two_one, hd10, hd11]; norm_num
  · rw [grnSymmDiffOp_two_one, hd20, hd21]; ring
  · rw [grnSymmDiffOp_two_two, hd10, hd11]; field_simp [h01, h10]; ring
  · rw [grnSymmDiffOp_two_two, hd20, hd21]; field_simp [h01, h10]; ring

/-- Direct verification of $\mathcal{D}_j U_k(x) = \delta_{jk}$ ($1 \le j, k \le 2$) in
Kronecker-delta form for $n = 2$. -/
theorem grnSymmDiffOp_two_grnDualCoord {r j k : ℕ} (hr : 1 ≤ r) (hj1 : 1 ≤ j) (hj2 : j ≤ 2)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2) {x : Fin 2 → ℂ} (hx : x ∈ distinctPowDomain 2 r) :
    grnSymmDiffOp j r (fun z ↦ MvPolynomial.eval z (grnDualCoord 2 k r ℂ)) x =
      if j = k then 1 else 0 := by
  obtain ⟨h11, h12, h21, h22⟩ := symmDiffOp_two_direct hr hx
  interval_cases j <;> interval_cases k
  · exact h11
  · exact h12
  · exact h21
  · exact h22

/-- Chain-rule presentation formulas for $n = 2$: if $r \ge 1$, $x \in \Omega'$, $\Phi$ is
differentiable at $(U_1(x), U_2(x))$, and $\phi(z) = \Phi(U_1(z), U_2(z))$ near $x$, then
$\Phi_{U_1} = \frac{\phi_{x_0}}{r x_0^{r-1}} + \frac{\phi_{x_1}}{r x_1^{r-1}}$ and
$\Phi_{U_2} = \frac{2}{x_1^r - x_0^r}\left(\frac{\phi_{x_0}}{r x_0^{r-1}} -
\frac{\phi_{x_1}}{r x_1^{r-1}}\right)$. -/
theorem chainRule_two_grnDualCoord {r : ℕ} (hr : 1 ≤ r) {φ Φ : (Fin 2 → ℂ) → ℂ}
    {x : Fin 2 → ℂ} (hx : x ∈ distinctPowDomain 2 r)
    (hΦ : DifferentiableAt ℂ Φ
      (fun j : Fin 2 ↦ MvPolynomial.eval x (grnDualCoord 2 (j.1 + 1) r ℂ)))
    (hφ : φ =ᶠ[nhds x]
      fun z ↦ Φ (fun j : Fin 2 ↦ MvPolynomial.eval z (grnDualCoord 2 (j.1 + 1) r ℂ))) :
    let U := fun j : Fin 2 ↦ MvPolynomial.eval x (grnDualCoord 2 (j.1 + 1) r ℂ)
    partialDeriv 0 Φ U = partialDeriv 0 φ x / ((r : ℂ) * x 0 ^ (r - 1)) +
        partialDeriv 1 φ x / ((r : ℂ) * x 1 ^ (r - 1)) ∧
      partialDeriv 1 Φ U = (2 / (x 1 ^ r - x 0 ^ r)) *
        (partialDeriv 0 φ x / ((r : ℂ) * x 0 ^ (r - 1)) -
          partialDeriv 1 φ x / ((r : ℂ) * x 1 ^ (r - 1))) := by
  intro U
  let u : (Fin 2 → ℂ) → (Fin 2 → ℂ) :=
    fun z j ↦ MvPolynomial.eval z (grnDualCoord 2 (j.1 + 1) r ℂ)
  have hd : ∀ i : Fin 2, deltaOp r i φ x =
      ∑ j : Fin 2, partialDeriv j Φ U * deltaOp r i (fun z ↦ u z j) x := fun i ↦ by
    rw [deltaOp_def, partialDeriv_congr_nhds i hφ,
      partialDeriv_comp i (fun j ↦ diffAt_eval_mvPoly _ x) hΦ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [deltaOp_def]; ring
  obtain ⟨h11, h12, h21, h22⟩ := symmDiffOp_two_direct hr hx
  have hD1 : grnSymmDiffOp 1 r φ x = partialDeriv 0 Φ U := by
    rw [grnSymmDiffOp_two_one, hd 0, hd 1]; simp_rw [Fin.sum_univ_two]
    linear_combination partialDeriv 0 Φ U * ((grnSymmDiffOp_two_one r (fun z ↦ u z 0) x).symm.trans
      h11) + partialDeriv 1 Φ U * ((grnSymmDiffOp_two_one r (fun z ↦ u z 1) x).symm.trans h12)
  have hD2 : grnSymmDiffOp 2 r φ x = partialDeriv 1 Φ U := by
    rw [grnSymmDiffOp_two_two, hd 0, hd 1]; simp_rw [Fin.sum_univ_two]
    linear_combination partialDeriv 0 Φ U * ((grnSymmDiffOp_two_two r (fun z ↦ u z 0) x).symm.trans
      h21) + partialDeriv 1 Φ U * ((grnSymmDiffOp_two_two r (fun z ↦ u z 1) x).symm.trans h22)
  constructor
  · rw [← hD1, grnSymmDiffOp_two_one, deltaOp_def, deltaOp_def, div_eq_mul_inv, div_eq_mul_inv]
    ring
  · rw [← hD2, grnSymmDiffOp_two_two, deltaOp_def, deltaOp_def,
      show x 0 ^ r - x 1 ^ r = -(x 1 ^ r - x 0 ^ r) by ring]
    simp only [div_eq_mul_inv, inv_neg]; ring

/-- Specialization at $r = 1$ ($S_2$ case): coordinates $U_1 = \frac{x_0 + x_1}{2}$,
$U_2 = -\frac{(x_0 - x_1)^2}{8}$, and Zemel's chain-rule formulas $\Phi_{U_1} = \phi_{x_0} +
\phi_{x_1}$, $\Phi_{U_2} = \frac{2(\phi_{x_0} - \phi_{x_1})}{x_1 - x_0}$ for $x_0 \neq x_1$. -/
theorem chainRule_two_one {φ Φ : (Fin 2 → ℂ) → ℂ} {x : Fin 2 → ℂ} (hx : x 0 ≠ x 1)
    (hΦ : DifferentiableAt ℂ Φ
      (fun j : Fin 2 ↦ MvPolynomial.eval x (grnDualCoord 2 (j.1 + 1) 1 ℂ)))
    (hφ : φ =ᶠ[nhds x]
      fun z ↦ Φ (fun j : Fin 2 ↦ MvPolynomial.eval z (grnDualCoord 2 (j.1 + 1) 1 ℂ))) :
    let U := fun j : Fin 2 ↦ MvPolynomial.eval x (grnDualCoord 2 (j.1 + 1) 1 ℂ)
    U 0 = (x 0 + x 1) / 2 ∧ U 1 = -(x 0 - x 1) ^ 2 / 8 ∧
      partialDeriv 0 Φ U = partialDeriv 0 φ x + partialDeriv 1 φ x ∧
      partialDeriv 1 Φ U = 2 * (partialDeriv 0 φ x - partialDeriv 1 φ x) / (x 1 - x 0) := by
  intro U
  let u : (Fin 2 → ℂ) → (Fin 2 → ℂ) :=
    fun z j ↦ MvPolynomial.eval z (grnDualCoord 2 (j.1 + 1) 1 ℂ)
  have hpd1 : ∀ i : Fin 2, partialDeriv i (fun z ↦ u z 0) x = 1 / 2 := fun i ↦ by
    rw [show (fun z ↦ u z 0) = fun z ↦ MvPolynomial.eval z (grnDualCoord 2 1 1 ℂ) from rfl,
      partialDeriv_eval, grnDualCoord_two_one, MvPolynomial.smul_eq_C_mul,
      MvPolynomial.pderiv_C_mul, map_add]; fin_cases i <;> simp
  have hpd2 : ∀ i : Fin 2, partialDeriv i (fun z ↦ u z 1) x =
      if i = 0 then -(x 0 - x 1) / 4 else (x 0 - x 1) / 4 := fun i ↦ by
    rw [show (fun z ↦ u z 1) = fun z ↦ MvPolynomial.eval z (grnDualCoord 2 2 1 ℂ) from rfl,
      partialDeriv_eval, grnDualCoord_two_two, MvPolynomial.smul_eq_C_mul,
      MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow, map_sub]; fin_cases i <;> simp <;> ring
  have hphi : ∀ i : Fin 2, partialDeriv i φ x = (1 / 2) * partialDeriv 0 Φ U +
      (if i = 0 then -(x 0 - x 1) / 4 else (x 0 - x 1) / 4) * partialDeriv 1 Φ U := fun i ↦ by
    rw [partialDeriv_congr_nhds i hφ, partialDeriv_comp i (fun j ↦ diffAt_eval_mvPoly _ x) hΦ,
      Fin.sum_univ_two, hpd1 i, hpd2 i]; dsimp only [U, u]; ring
  have h0 := hphi 0; have h1 := hphi 1; simp only [↓reduceIte, one_ne_zero] at h0 h1
  refine ⟨by dsimp [U]; rw [eval_grnDualCoord_two_one, pow_one, pow_one],
    by dsimp [U]; rw [eval_grnDualCoord_two_two, pow_one, pow_one],
    by linear_combination -h0 - h1, ?_⟩
  field_simp [sub_ne_zero.mpr hx.symm]; linear_combination -2 * h0 + 2 * h1

end TwoVariables

section ThreeVariables

/-- Classical cubic identity: if $a + b + c = 0$, then $a^3 + b^3 + c^3 = 3 a b c$. -/
theorem sum_cube_eq_three_mul_of_sum_eq_zero {R : Type*} [CommRing R] {a b c : R}
    (h : a + b + c = 0) : a ^ 3 + b ^ 3 + c ^ 3 = 3 * a * b * c := by
  linear_combination (a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a) * h

/-- Explicit formula $E_1(x_0, x_1, x_2) = x_0^r + x_1^r + x_2^r$ for $n = 3$. -/
theorem grnEsymm_three_one (R : Type*) [CommSemiring R] (r : ℕ) :
    grnEsymm 3 R r 1 = MvPolynomial.X 0 ^ r + MvPolynomial.X 1 ^ r + MvPolynomial.X 2 ^ r := by
  rw [grnEsymm_def, MvPolynomial.esymm_one, Fin.sum_univ_three, map_add, map_add,
    powSubst_X, powSubst_X, powSubst_X]

/-- Explicit formula $E_2(x_0, x_1, x_2) = x_0^r x_1^r + x_0^r x_2^r + x_1^r x_2^r$ for $n = 3$. -/
theorem grnEsymm_three_two (R : Type*) [CommSemiring R] (r : ℕ) :
    grnEsymm 3 R r 2 = MvPolynomial.X 0 ^ r * MvPolynomial.X 1 ^ r +
      MvPolynomial.X 0 ^ r * MvPolynomial.X 2 ^ r +
      MvPolynomial.X 1 ^ r * MvPolynomial.X 2 ^ r := by
  rw [grnEsymm_def, ← esymmSubset_univ, esymmSubset_def,
    show (Finset.univ : Finset (Fin 3)).powersetCard 2 = {{0, 1}, {0, 2}, {1, 2}} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
  simp only [map_add, map_mul, powSubst_X]; ring

/-- Explicit formula $E_3(x_0, x_1, x_2) = x_0^r x_1^r x_2^r$ for $n = 3$. -/
theorem grnEsymm_three_three (R : Type*) [CommSemiring R] (r : ℕ) :
    grnEsymm 3 R r 3 = MvPolynomial.X 0 ^ r * MvPolynomial.X 1 ^ r * MvPolynomial.X 2 ^ r := by
  rw [grnEsymm_def, ← esymmSubset_univ, esymmSubset_def,
    show (Finset.univ : Finset (Fin 3)).powersetCard 3 = {{0, 1, 2}} by decide,
    Finset.sum_singleton, Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
  simp only [map_mul, powSubst_X]; ring

/-- Explicit formula $U_1(x) = \frac{1}{3}(x_0^r + x_1^r + x_2^r)$ for $n = 3$. -/
theorem grnDualCoord_three_one (R : Type*) [Field R] [CharZero R] (r : ℕ) :
    grnDualCoord 3 1 r R =
      ((3 : R)⁻¹) • (MvPolynomial.X 0 ^ r + MvPolynomial.X 1 ^ r + MvPolynomial.X 2 ^ r) := by
  rw [grnDualCoord_one r R (by decide), Fin.sum_univ_three]; norm_num

/-- Explicit formula
$U_2(x) = -\frac{1}{36}\big((x_0^r - x_1^r)^2 + (x_1^r - x_2^r)^2 + (x_2^r - x_0^r)^2\big)$
for $n = 3$. -/
theorem grnDualCoord_three_two (R : Type*) [Field R] [CharZero R] (r : ℕ) :
    grnDualCoord 3 2 r R = (-(36 : R)⁻¹) • ((MvPolynomial.X 0 ^ r - MvPolynomial.X 1 ^ r) ^ 2 +
      (MvPolynomial.X 1 ^ r - MvPolynomial.X 2 ^ r) ^ 2 +
      (MvPolynomial.X 2 ^ r - MvPolynomial.X 0 ^ r) ^ 2) := by
  apply eq_of_smul_eq (by norm_num : (36 : R) ≠ 0)
  rw [grnDualCoord_def, univ_partition_two, Finset.sum_pair (part_ne (by decide)), dualCoeff_two,
    dualCoeff_two, grnNormEsymmPart_sing (n := 3) R r 2 (by decide) partTwo rfl,
    grnNormEsymmPart_pair (n := 3) R r 1 1 (by decide) (by decide) partOneOne rfl,
    grnEsymm_three_one, grnEsymm_three_two]
  simp_rw [smul_add, smul_smul]
  norm_num [partTwo, partOneOne, Multiset.insert_eq_cons, Nat.factorial]
  simp only [MvPolynomial.smul_eq_C_mul, map_ofNat]; ring

/-- Explicit formula $U_3(x) = \frac{1}{6}(x_0^r - U_1)(x_1^r - U_1)(x_2^r - U_1)$ for $n = 3$,
connected via $a + b + c = 0 \implies a^3 + b^3 + c^3 = 3 a b c$. -/
theorem grnDualCoord_three_three (R : Type*) [Field R] [CharZero R] (r : ℕ) :
    grnDualCoord 3 3 r R = ((6 : R)⁻¹) • ((MvPolynomial.X 0 ^ r - grnDualCoord 3 1 r R) *
      (MvPolynomial.X 1 ^ r - grnDualCoord 3 1 r R) *
      (MvPolynomial.X 2 ^ r - grnDualCoord 3 1 r R)) := by
  have hp111 : grnNormEsymmPart 3 R r partOneOneOne = ((27 : R)⁻¹) • grnEsymm 3 R r 1 ^ 3 := by
    rw [grnNormEsymmPart_def, normEsymmPart_def, show partOneOneOne.parts = {1, 1, 1} from rfl]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton, map_mul, ← grnNormEsymm_def,
      grnNormEsymm_eq 3 R r 1 (by decide)]
    simp_rw [smul_mul_assoc, mul_smul_comm, smul_smul]; congr 1; · norm_num [Nat.factorial]
    · ring
  let U1 := grnDualCoord 3 1 r R
  let a := MvPolynomial.X (0 : Fin 3) ^ r - U1
  let b := MvPolynomial.X (1 : Fin 3) ^ r - U1
  let c := MvPolynomial.X (2 : Fin 3) ^ r - U1
  have hsum_zero : a + b + c = 0 := by
    apply eq_of_smul_eq (by norm_num : (3 : R) ≠ 0)
    simp only [a, b, c, U1, grnDualCoord_three_one, smul_add, smul_sub, smul_smul, smul_zero]
    norm_num; simp only [MvPolynomial.smul_eq_C_mul, map_ofNat]; ring
  have hsum_cubes : grnDualCoord 3 3 r R = ((18 : R)⁻¹) • (a ^ 3 + b ^ 3 + c ^ 3) := by
    apply eq_of_smul_eq (by norm_num : (486 : R) ≠ 0)
    have h3 : ∀ i : Fin 3, (3 : R) • (MvPolynomial.X i ^ r - U1) = (3 : R) • MvPolynomial.X i ^ r -
        (MvPolynomial.X 0 ^ r + MvPolynomial.X 1 ^ r + MvPolynomial.X 2 ^ r) := fun i ↦ by
      rw [smul_sub]; dsimp [U1]; rw [grnDualCoord_three_one, smul_smul]; norm_num
    rw [show (486 : R) • (((18 : R)⁻¹) • (a ^ 3 + b ^ 3 + c ^ 3)) =
        ((3 : R) • a) ^ 3 + ((3 : R) • b) ^ 3 + ((3 : R) • c) ^ 3 by
      rw [smul_smul]; norm_num; simp only [MvPolynomial.smul_eq_C_mul, map_ofNat]; ring]
    dsimp [a, b, c]; rw [h3 0, h3 1, h3 2, grnDualCoord_def, univ_partition_three,
      Finset.sum_insert (by simp [part_ne (a := partThree) (b := partTwoOne) (by decide),
        part_ne (a := partThree) (b := partOneOneOne) (by decide)]),
      Finset.sum_pair (part_ne (by decide)), dualCoeff_three, dualCoeff_three, dualCoeff_three,
      grnNormEsymmPart_sing (n := 3) R r 3 le_rfl partThree rfl,
      grnNormEsymmPart_pair (n := 3) R r 2 1 (by decide) (by decide) partTwoOne rfl,
      hp111, grnEsymm_three_one, grnEsymm_three_two, grnEsymm_three_three]
    simp_rw [smul_add, smul_smul]
    norm_num [partThree, partTwoOne, partOneOneOne, Multiset.insert_eq_cons, Nat.factorial]
    simp only [MvPolynomial.smul_eq_C_mul, map_ofNat]; ring
  rw [hsum_cubes, sum_cube_eq_three_mul_of_sum_eq_zero hsum_zero]
  apply eq_of_smul_eq (by norm_num : (18 : R) ≠ 0)
  simp_rw [smul_smul]; norm_num; simp only [MvPolynomial.smul_eq_C_mul, map_ofNat]; ring

/-- Evaluation of $U_1(x)$ at $x \in \mathbb{C}^3$. -/
theorem eval_grnDualCoord_three_one (r : ℕ) (x : Fin 3 → ℂ) :
    MvPolynomial.eval x (grnDualCoord 3 1 r ℂ) = (x 0 ^ r + x 1 ^ r + x 2 ^ r) / 3 := by
  rw [grnDualCoord_three_one, MvPolynomial.smul_eq_C_mul]; simp; ring

/-- Evaluation of $U_2(x)$ at $x \in \mathbb{C}^3$. -/
theorem eval_grnDualCoord_three_two (r : ℕ) (x : Fin 3 → ℂ) :
    MvPolynomial.eval x (grnDualCoord 3 2 r ℂ) =
      -((x 0 ^ r - x 1 ^ r) ^ 2 + (x 1 ^ r - x 2 ^ r) ^ 2 + (x 2 ^ r - x 0 ^ r) ^ 2) / 36 := by
  rw [grnDualCoord_three_two, MvPolynomial.smul_eq_C_mul]; simp; ring

/-- Evaluation of $U_3(x)$ at $x \in \mathbb{C}^3$. -/
theorem eval_grnDualCoord_three_three (r : ℕ) (x : Fin 3 → ℂ) :
    let u1 := MvPolynomial.eval x (grnDualCoord 3 1 r ℂ)
    MvPolynomial.eval x (grnDualCoord 3 3 r ℂ) =
      (x 0 ^ r - u1) * (x 1 ^ r - u1) * (x 2 ^ r - u1) / 6 := by
  rw [grnDualCoord_three_three, MvPolynomial.smul_eq_C_mul]; simp; ring

/-- Explicit $n = 3$ formula $\mathcal{D}_1 = \Delta_0 + \Delta_1 + \Delta_2$. -/
theorem grnSymmDiffOp_three_one (r : ℕ) (φ : (Fin 3 → ℂ) → ℂ) (x : Fin 3 → ℂ) :
    grnSymmDiffOp 1 r φ x = deltaOp r 0 φ x + deltaOp r 1 φ x + deltaOp r 2 φ x := by
  rw [grnSymmDiffOp_one, Fin.sum_univ_three]

/-- Explicit $n = 3$ formula for $\mathcal{D}_2$. -/
theorem grnSymmDiffOp_three_two (r : ℕ) (φ : (Fin 3 → ℂ) → ℂ) (x : Fin 3 → ℂ) :
    grnSymmDiffOp 2 r φ x =
      2 * (deltaOp r 0 φ x * (1 / (x 1 ^ r - x 0 ^ r) + 1 / (x 2 ^ r - x 0 ^ r)) +
        deltaOp r 1 φ x * (1 / (x 0 ^ r - x 1 ^ r) + 1 / (x 2 ^ r - x 1 ^ r)) +
        deltaOp r 2 φ x * (1 / (x 0 ^ r - x 2 ^ r) + 1 / (x 1 ^ r - x 2 ^ r))) := by
  rw [grnSymmDiffOp_def, show (Finset.univ : Finset (Fin 3)).powersetCard 2 =
      {{0, 1}, {0, 2}, {1, 2}} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [grnDiffOp_def, Nat.factorial_two, Nat.cast_ofNat, Finset.sum_pair (by decide :
    (0 : Fin 3) ≠ 1), Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2),
    Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
  rw [show ({0, 1} : Finset (Fin 3)).erase 0 = {1} by decide,
    show ({0, 1} : Finset (Fin 3)).erase 1 = {0} by decide,
    show ({0, 2} : Finset (Fin 3)).erase 0 = {2} by decide,
    show ({0, 2} : Finset (Fin 3)).erase 2 = {0} by decide,
    show ({1, 2} : Finset (Fin 3)).erase 1 = {2} by decide,
    show ({1, 2} : Finset (Fin 3)).erase 2 = {1} by decide]
  simp only [Finset.prod_singleton]; ring

/-- Explicit $n = 3$ formula for $\mathcal{D}_3$. -/
theorem grnSymmDiffOp_three_three (r : ℕ) (φ : (Fin 3 → ℂ) → ℂ) (x : Fin 3 → ℂ) :
    grnSymmDiffOp 3 r φ x =
      6 * (deltaOp r 0 φ x / ((x 1 ^ r - x 0 ^ r) * (x 2 ^ r - x 0 ^ r)) +
        deltaOp r 1 φ x / ((x 0 ^ r - x 1 ^ r) * (x 2 ^ r - x 1 ^ r)) +
        deltaOp r 2 φ x / ((x 0 ^ r - x 2 ^ r) * (x 1 ^ r - x 2 ^ r))) := by
  rw [grnSymmDiffOp_def, show (Finset.univ : Finset (Fin 3)).powersetCard 3 = {Finset.univ} by
    decide, Finset.sum_singleton, grnDiffOp_def, Fin.sum_univ_three,
    show (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} by decide,
    show (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} by decide,
    show (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} by decide]
  simp only [Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]; norm_num

/-- Direct computation of $\Delta_i U_1(x) = 1/3$ for $n = 3$, $r \ge 1$, and $x \in \Omega$. -/
theorem deltaOp_three_grnDualCoord_one {r : ℕ} (hr : 1 ≤ r) (i : Fin 3) {x : Fin 3 → ℂ}
    (hx : x ∈ regularDomain 3) :
    deltaOp r i (fun z ↦ MvPolynomial.eval z (grnDualCoord 3 1 r ℂ)) x = 1 / 3 := by
  rw [deltaOp_mvPoly i _ x, grnDualCoord_three_one, MvPolynomial.smul_eq_C_mul,
    MvPolynomial.pderiv_C_mul, map_add, map_add, map_mul, MvPolynomial.eval_C, map_add, map_add,
    eval_pderiv_X_pow, eval_pderiv_X_pow, eval_pderiv_X_pow]
  fin_cases i <;> simp <;>
    field_simp [Nat.cast_ne_zero.mpr (by omega : r ≠ 0), hx 0, hx 1, hx 2]

/-- Direct computation of $\Delta_i U_2(x)$ for $n = 3$, $r \ge 1$, and $x \in \Omega$. -/
theorem deltaOp_three_grnDualCoord_two {r : ℕ} (hr : 1 ≤ r) {x : Fin 3 → ℂ}
    (hx : x ∈ regularDomain 3) :
    let u1 := MvPolynomial.eval x (grnDualCoord 3 1 r ℂ)
    deltaOp r 0 (fun z ↦ MvPolynomial.eval z (grnDualCoord 3 2 r ℂ)) x = -(x 0 ^ r - u1) / 6 ∧
      deltaOp r 1 (fun z ↦ MvPolynomial.eval z (grnDualCoord 3 2 r ℂ)) x = -(x 1 ^ r - u1) / 6 ∧
      deltaOp r 2 (fun z ↦ MvPolynomial.eval z (grnDualCoord 3 2 r ℂ)) x = -(x 2 ^ r - u1) / 6 := by
  refine ⟨?_, ?_, ?_⟩ <;> (
    rw [deltaOp_mvPoly _ _ x, grnDualCoord_three_two, MvPolynomial.smul_eq_C_mul,
      MvPolynomial.pderiv_C_mul, map_add, map_add, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_pow, MvPolynomial.pderiv_pow, map_sub, map_sub, map_sub]
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat, map_mul, MvPolynomial.eval_C,
      map_add, map_ofNat, map_sub, map_pow, MvPolynomial.eval_X, eval_pderiv_X_pow]
    rw [eval_grnDualCoord_three_one]; simp
    field_simp [Nat.cast_ne_zero.mpr (by omega : r ≠ 0), hx 0, hx 1, hx 2]; ring)

/-- Direct computation of $\Delta_i U_3(x)$ for $n = 3$, $r \ge 1$, and $x \in \Omega$. -/
theorem deltaOp_three_grnDualCoord_three {r : ℕ} (hr : 1 ≤ r) {x : Fin 3 → ℂ}
    (hx : x ∈ regularDomain 3) :
    let u1 := MvPolynomial.eval x (grnDualCoord 3 1 r ℂ)
    let a := x 0 ^ r - u1; let b := x 1 ^ r - u1; let c := x 2 ^ r - u1
    deltaOp r 0 (fun z ↦ MvPolynomial.eval z (grnDualCoord 3 3 r ℂ)) x = (a ^ 2 + 2 * b * c) / 18 ∧
      deltaOp r 1 (fun z ↦ MvPolynomial.eval z (grnDualCoord 3 3 r ℂ)) x =
        (b ^ 2 + 2 * c * a) / 18 ∧
      deltaOp r 2 (fun z ↦ MvPolynomial.eval z (grnDualCoord 3 3 r ℂ)) x =
        (c ^ 2 + 2 * a * b) / 18 := by
  let U1 := grnDualCoord 3 1 r ℂ
  have hfact : ∀ i j : Fin 3,
      MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.X j ^ r - U1)) =
        ((r : ℂ) * x i ^ (r - 1)) * ((if j = i then 1 else 0) - 1 / 3) := fun i j ↦ by
    have hd := deltaOp_three_grnDualCoord_one hr i hx
    rw [deltaOp_mvPoly i U1 x, inv_mul_eq_iff_eq_mul₀ (mul_pow_pred_ne_zero hr hx i)] at hd
    rw [map_sub, map_sub, eval_pderiv_X_pow, hd]; split_ifs <;> ring
  have hmain : ∀ i : Fin 3, deltaOp r i (fun z ↦ MvPolynomial.eval z (grnDualCoord 3 3 r ℂ)) x =
      let c (j : Fin 3) := (if j = i then (1 : ℂ) else 0) - 1 / 3
      let t (j : Fin 3) := x j ^ r - MvPolynomial.eval x U1
      (c 0 * t 1 * t 2 + t 0 * c 1 * t 2 + t 0 * t 1 * c 2) / 6 := fun i ↦ by
    rw [deltaOp_mvPoly i _ x, grnDualCoord_three_three ℂ r, MvPolynomial.smul_eq_C_mul,
      MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul]
    simp only [map_mul, MvPolynomial.eval_C, map_add]
    rw [hfact i 0, hfact i 1, hfact i 2]; simp only [map_sub, map_pow, MvPolynomial.eval_X]
    set d := (r : ℂ) * x i ^ (r - 1)
    rw [show ∀ c0 c1 c2 A B C : ℂ,
        d⁻¹ * ((6 : ℂ)⁻¹ * (((d * c0) * B + A * (d * c1)) * C + A * B * (d * c2))) =
          d⁻¹ * (d * ((c0 * B * C + A * c1 * C + A * B * c2) / 6)) from fun _ _ _ _ _ _ ↦ by ring,
      inv_mul_cancel_left₀ (mul_pow_pred_ne_zero hr hx i)]
  refine ⟨?_, ?_, ?_⟩ <;> · rw [hmain _, eval_grnDualCoord_three_one]; simp; ring

end ThreeVariables

section DividedDiffLemma

private lemma lem_divdiff_lagrange {F : Type*} [Field F] {a b c : F} (hab : a ≠ b) (hbc : b ≠ c)
    (hca : c ≠ a) (hsum : a + b + c = 0) {m : ℕ} (hm : m ≤ 3) :
    Lagrange.interpolate Finset.univ ![a, b, c] (fun i ↦ ![a, b, c] i ^ m) =
      if m ≤ 2 then Polynomial.X ^ m
      else -Polynomial.C (a * b + b * c + c * a) * Polynomial.X + Polynomial.C (a * b * c) := by
  let v : Fin 3 → F := ![a, b, c]
  have hvs : Set.InjOn v (Finset.univ : Finset (Fin 3)) := fun i _ j _ hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [v]
  split_ifs with hm2
  · symm; refine Lagrange.eq_interpolate_of_eval_eq (fun i ↦ v i ^ m) hvs ?_ fun i _ ↦ by
      simp [v]
    rw [Finset.card_fin, Polynomial.degree_X_pow]; exact Nat.cast_lt.mpr (by omega)
  · obtain rfl : m = 3 := by omega
    let P : Polynomial F :=
      -Polynomial.C (a * b + b * c + c * a) * Polynomial.X + Polynomial.C (a * b * c)
    have hP_eq : P = Polynomial.X ^ 3 - (Polynomial.X - Polynomial.C a) *
        (Polynomial.X - Polynomial.C b) * (Polynomial.X - Polynomial.C c) := by
      calc P = Polynomial.C (a + b + c) * Polynomial.X ^ 2 -
          Polynomial.C (a * b + b * c + c * a) * Polynomial.X + Polynomial.C (a * b * c) := by
            dsimp [P]; rw [hsum, map_zero, zero_mul, zero_sub, neg_mul]
        _ = _ := by simp only [map_add, map_mul]; ring
    have hdeg : P.degree < ((Finset.univ : Finset (Fin 3)).card : WithBot ℕ) := by
      rw [Finset.card_fin, Polynomial.degree_lt_iff_coeff_zero]; intro k hk
      dsimp only [P]
      rw [Polynomial.coeff_add, neg_mul, Polynomial.coeff_neg, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C]
      split_ifs <;> first | omega | simp
    symm; refine Lagrange.eq_interpolate_of_eval_eq (fun i ↦ v i ^ 3) hvs hdeg fun i _ ↦ ?_
    change Polynomial.eval (v i) P = v i ^ 3; rw [hP_eq]; fin_cases i <;> simp [v]

/-- Divided differences at three points summing to zero: for pairwise distinct $a, b, c \in F$
with $a + b + c = 0$, $\sum_{\mathrm{cyc}} \frac{a^m}{(a-b)(a-c)}$ equals $1$ for $m = 2$ and $0$
for $m = 0, 1, 3$; moreover $b c = a^2 + e_2$, $c a = b^2 + e_2$, $a b = c^2 + e_2$ where
$e_2 = ab + bc + ca$. -/
theorem lem_divdiff {F : Type*} [Field F] {a b c : F} (hab : a ≠ b) (hbc : b ≠ c)
    (hca : c ≠ a) (hsum : a + b + c = 0) :
    (∀ m : ℕ, m ≤ 3 →
      a ^ m / ((a - b) * (a - c)) + b ^ m / ((b - c) * (b - a)) +
        c ^ m / ((c - a) * (c - b)) = if m = 2 then 1 else 0) ∧
    (let e2 := a * b + b * c + c * a
     b * c = a ^ 2 + e2 ∧ c * a = b ^ 2 + e2 ∧ a * b = c ^ 2 + e2) := by
  let v : Fin 3 → F := ![a, b, c]
  have hvs : Set.InjOn v (Finset.univ : Finset (Fin 3)) := fun i _ j _ hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [v]
  have hsum_eval : ∀ m : ℕ, (Lagrange.interpolate Finset.univ v (fun i ↦ v i ^ m)).coeff 2 =
      a ^ m / ((a - b) * (a - c)) + b ^ m / ((b - c) * (b - a)) +
        c ^ m / ((c - a) * (c - b)) := fun m ↦ by
    have hc := Lagrange.coeff_eq_sum hvs (Lagrange.degree_interpolate_lt (fun i ↦ v i ^ m) hvs)
    rw [show (Finset.univ : Finset (Fin 3)).card - 1 = 2 by decide] at hc
    rw [hc, Fin.sum_univ_three]
    simp only [Lagrange.eval_interpolate_at_node _ hvs (Finset.mem_univ _)]
    rw [show (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} by decide,
      show (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} by decide,
      show (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} by decide,
      Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  refine ⟨fun m hm ↦ ?_, ⟨by linear_combination -a * hsum,
    by linear_combination -b * hsum, by linear_combination -c * hsum⟩⟩
  rw [← hsum_eval m, lem_divdiff_lagrange hab hbc hca hsum hm]
  interval_cases m <;> simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_X]

end DividedDiffLemma

section ThreeVariablesVerification

private lemma recip_sum_eq {a b c : ℂ} (hab : a ≠ b) (hca : c ≠ a) (hsum : a + b + c = 0) :
    1 / (b - a) + 1 / (c - a) = -3 * a / ((a - b) * (a - c)) := by
  have := sub_ne_zero.mpr hab.symm; have := sub_ne_zero.mpr hca
  calc 1 / (b - a) + 1 / (c - a)
      = (b + c - 2 * a) / ((b - a) * (c - a)) := by field_simp; ring
    _ = -3 * a / ((a - b) * (a - c)) := by
        rw [show b + c - 2 * a = -3 * a by linear_combination hsum,
          show (b - a) * (c - a) = (a - b) * (a - c) by ring]

/-- Direct verification of all nine identities $\mathcal{D}_j U_k(x) = \delta_{jk}$
($1 \le j, k \le 3$) for $n = 3$, $r \ge 1$, and $x \in \Omega'$ using `lem_divdiff`. -/
theorem symmDiffOp_three_direct {r : ℕ} (hr : 1 ≤ r) {x : Fin 3 → ℂ}
    (hx : x ∈ distinctPowDomain 3 r) :
    (grnSymmDiffOp 1 r (fun z ↦ MvPolynomial.eval z (grnDualCoord 3 1 r ℂ)) x = 1 ∧
     grnSymmDiffOp 1 r (fun z ↦ MvPolynomial.eval z (grnDualCoord 3 2 r ℂ)) x = 0 ∧
     grnSymmDiffOp 1 r (fun z ↦ MvPolynomial.eval z (grnDualCoord 3 3 r ℂ)) x = 0) ∧
    (grnSymmDiffOp 2 r (fun z ↦ MvPolynomial.eval z (grnDualCoord 3 1 r ℂ)) x = 0 ∧
     grnSymmDiffOp 2 r (fun z ↦ MvPolynomial.eval z (grnDualCoord 3 2 r ℂ)) x = 1 ∧
     grnSymmDiffOp 2 r (fun z ↦ MvPolynomial.eval z (grnDualCoord 3 3 r ℂ)) x = 0) ∧
    (grnSymmDiffOp 3 r (fun z ↦ MvPolynomial.eval z (grnDualCoord 3 1 r ℂ)) x = 0 ∧
     grnSymmDiffOp 3 r (fun z ↦ MvPolynomial.eval z (grnDualCoord 3 2 r ℂ)) x = 0 ∧
     grnSymmDiffOp 3 r (fun z ↦ MvPolynomial.eval z (grnDualCoord 3 3 r ℂ)) x = 1) := by
  have hd1 := fun i ↦ deltaOp_three_grnDualCoord_one hr i hx.1
  obtain ⟨hd20, hd21, hd22⟩ := deltaOp_three_grnDualCoord_two hr hx.1
  obtain ⟨hd30, hd31, hd32⟩ := deltaOp_three_grnDualCoord_three hr hx.1
  set a := x 0 ^ r - MvPolynomial.eval x (grnDualCoord 3 1 r ℂ)
  set b := x 1 ^ r - MvPolynomial.eval x (grnDualCoord 3 1 r ℂ)
  set c := x 2 ^ r - MvPolynomial.eval x (grnDualCoord 3 1 r ℂ)
  have hsum : a + b + c = 0 := by dsimp [a, b, c]; rw [eval_grnDualCoord_three_one]; ring
  have hab : a ≠ b := fun h ↦ hx.2 0 1 (by decide) (by dsimp [a, b] at h; linear_combination h)
  have hbc : b ≠ c := fun h ↦ hx.2 1 2 (by decide) (by dsimp [b, c] at h; linear_combination h)
  have hca : c ≠ a := fun h ↦ hx.2 2 0 (by decide) (by dsimp [c, a] at h; linear_combination h)
  obtain ⟨hdiv, hbc_e2, hca_e2, hab_e2⟩ := lem_divdiff hab hbc hca hsum
  have hm0 : 1 / ((a - b) * (a - c)) + 1 / ((b - c) * (b - a)) +
      1 / ((c - a) * (c - b)) = 0 := by simpa using hdiv 0 (by decide)
  have hm1 : a / ((a - b) * (a - c)) + b / ((b - c) * (b - a)) +
      c / ((c - a) * (c - b)) = 0 := by simpa using hdiv 1 (by decide)
  have hm2 : a ^ 2 / ((a - b) * (a - c)) + b ^ 2 / ((b - c) * (b - a)) +
      c ^ 2 / ((c - a) * (c - b)) = 1 := by simpa using hdiv 2 (by decide)
  have hm3 : a ^ 3 / ((a - b) * (a - c)) + b ^ 3 / ((b - c) * (b - a)) +
      c ^ 3 / ((c - a) * (c - b)) = 0 := by simpa using hdiv 3 (by decide)
  obtain ⟨d10, d20, d01, d21, d02, d12⟩ :
      x 1 ^ r - x 0 ^ r = b - a ∧ x 2 ^ r - x 0 ^ r = c - a ∧ x 0 ^ r - x 1 ^ r = a - b ∧
        x 2 ^ r - x 1 ^ r = c - b ∧ x 0 ^ r - x 2 ^ r = a - c ∧ x 1 ^ r - x 2 ^ r = b - c := by
    dsimp [a, b, c]; exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
  have hrecip_a := recip_sum_eq hab hca hsum
  have hrecip_b : 1 / (a - b) + 1 / (c - b) = -3 * b / ((b - c) * (b - a)) := by
    rw [add_comm]; exact recip_sum_eq hbc hab (by linear_combination hsum)
  have hrecip_c := recip_sum_eq hca hbc (by linear_combination hsum)
  have hpair : ∀ u v : ℂ, u ≠ v → u / (v - u) + v / (u - v) = -1 := fun u v huv ↦ by
    have := sub_ne_zero.mpr huv; have := sub_ne_zero.mpr huv.symm; field_simp; ring
  let e2 := a * b + b * c + c * a
  obtain ⟨hn1, hn2, hn3⟩ : a ^ 2 + 2 * b * c = 3 * a ^ 2 + 2 * e2 ∧
      b ^ 2 + 2 * c * a = 3 * b ^ 2 + 2 * e2 ∧ c ^ 2 + 2 * a * b = 3 * c ^ 2 + 2 * e2 :=
    ⟨by linear_combination 2 * hbc_e2, by linear_combination 2 * hca_e2,
      by linear_combination 2 * hab_e2⟩
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [grnSymmDiffOp_three_one, hd1 0, hd1 1, hd1 2]; norm_num
  · rw [grnSymmDiffOp_three_one, hd20, hd21, hd22]; linear_combination -(1 / 6) * hsum
  · rw [grnSymmDiffOp_three_one, hd30, hd31, hd32]; linear_combination ((a + b + c) / 18) * hsum
  · rw [grnSymmDiffOp_three_two, hd1 0, hd1 1, hd1 2, d10, d20, d01, d21, d02, d12]
    field_simp [sub_ne_zero.mpr hab, sub_ne_zero.mpr hbc, sub_ne_zero.mpr hca]; ring
  · rw [grnSymmDiffOp_three_two, hd20, hd21, hd22, d10, d20, d01, d21, d02, d12]
    linear_combination -(1 / 3) * (hpair a b hab + hpair b c hbc + hpair c a hca)
  · rw [grnSymmDiffOp_three_two, hd30, hd31, hd32, d10, d20, d01, d21, d02, d12,
      hrecip_a, hrecip_b, hrecip_c]
    linear_combination -(1 / 3) * (hm3 + 2 * a * b * c * hm0)
  · rw [grnSymmDiffOp_three_three, hd1 0, hd1 1, hd1 2, d10, d20, d01, d21, d02, d12]
    linear_combination 2 * hm0
  · rw [grnSymmDiffOp_three_three, hd20, hd21, hd22, d10, d20, d01, d21, d02, d12]
    linear_combination -hm1
  · rw [grnSymmDiffOp_three_three, hd30, hd31, hd32, d10, d20, d01, d21, d02, d12, hn1, hn2, hn3]
    linear_combination hm2 + (2 / 3) * e2 * hm0

/-- Direct verification of $\mathcal{D}_j U_k(x) = \delta_{jk}$ ($1 \le j, k \le 3$) in
Kronecker-delta form for $n = 3$. -/
theorem grnSymmDiffOp_three_grnDualCoord {r j k : ℕ} (hr : 1 ≤ r) (hj1 : 1 ≤ j) (hj3 : j ≤ 3)
    (hk1 : 1 ≤ k) (hk3 : k ≤ 3) {x : Fin 3 → ℂ} (hx : x ∈ distinctPowDomain 3 r) :
    grnSymmDiffOp j r (fun z ↦ MvPolynomial.eval z (grnDualCoord 3 k r ℂ)) x =
      if j = k then 1 else 0 := by
  obtain ⟨⟨h11, h12, h13⟩, ⟨h21, h22, h23⟩, ⟨h31, h32, h33⟩⟩ := symmDiffOp_three_direct hr hx
  interval_cases j <;> interval_cases k
  · exact h11
  · exact h12
  · exact h13
  · exact h21
  · exact h22
  · exact h23
  · exact h31
  · exact h32
  · exact h33

end ThreeVariablesVerification

end Papers.arxiv_2608_18139

end
