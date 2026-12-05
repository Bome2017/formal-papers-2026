module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Burgin, Anastasios Fragkos, David
   Kruzel, Michael Lacey, Amelia Stokolosa, "Reasonable bounds for Restricted Polynomial
   Progressions in $\mathbb F^n_p$", arXiv:2610.12831, https://arxiv.org/abs/2610.12831.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12831.Defs
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Equal-Characteristic Elimination of Abelian Embeddings

This module formalizes the equal-characteristic ruling-out of abelian embeddings into
$(\mathbb{F}_p, +)$ together with the sharpness remark for $M \ge \ell + 1$.

1. `exists_nontrivial_embedding_of_card_lt` and `exists_nontrivial_sameChar_embedding_of_le`:
   when $|Y'| < \ell$ (in particular when $M \le \ell$), there exists a nontrivial abelian
   embedding into $(\mathbb{F}_p, +)$ built from a nontrivial vector in the kernel of the
   $Y' \times \ell$ matrix $(y^j)$.
2. `sameChar_constant` (and corollaries `sameChar_constant_of_stepAlphabet`,
   `sameChar_constant_of_progSupport`): when $\ell \ge 1$, $M \ge \ell + 1$, and $p > M$ is
   prime, every abelian embedding $f_0, \dots, f_\ell : \mathbb{F}_p \to \mathbb{F}_p$ of the
   restricted progression set is constant, proved via the quotient ring
   $R = \mathbb{F}_p[T] / (T^p - 1)$, nilpotency $(T - 1)^p = 0$, the Vandermonde
   determinant, and the adjugate identity.

## Source correspondence

- `final_draft_with_quantitative_bounds.tex`:
  - Section 3: `exists_nontrivial_embedding_of_card_lt`,
    `exists_nontrivial_sameChar_embedding_of_le`.
  - Section 3 & Section 4: `sameChar_constant`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_2610_12831

/-! ### Sharpness of the Threshold $M \ge \ell + 1$ -/

section Sharpness

/-- Any step set $Y = \{0\} \cup Y'$ with $Y' \subseteq \mathbb{F}_p \setminus \{0\}$ and
$|Y'| < \ell$ admits a nontrivial abelian embedding into $(\mathbb{F}_p, +)$. -/
theorem exists_nontrivial_embedding_of_card_lt {ℓ p : ℕ} (hp : Nat.Prime p) (_hℓ : 1 ≤ ℓ)
    {Y' : Finset (ZMod p)} (_h0 : (0 : ZMod p) ∉ Y') (hcard : Y'.card < ℓ) :
    ∃ f : Fin (ℓ + 1) → ZMod p → ZMod p,
      (∀ x : ZMod p, ∀ y ∈ insert (0 : ZMod p) Y',
        f 0 x + ∑ j : Fin ℓ, f j.succ (x + y ^ (j.1 + 1)) = 0) ∧
      (∃ j : Fin (ℓ + 1), ∃ x₁ x₂ : ZMod p, f j x₁ ≠ f j x₂) := by
  have : Fact p.Prime := ⟨hp⟩
  let L : (Fin ℓ → ZMod p) →ₗ[ZMod p] (Y' → ZMod p) :=
    { toFun := fun c y ↦ ∑ j : Fin ℓ, c j * (y.1) ^ (j.1 + 1)
      map_add' := fun c₁ c₂ ↦ by
        ext y
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by
        ext y
        simp [Finset.mul_sum, mul_assoc] }
  have hfin_dom : Module.finrank (ZMod p) (Fin ℓ → ZMod p) = ℓ := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Module.finrank_self, smul_eq_mul, mul_one]
  have hfin_cod : Module.finrank (ZMod p) (Y' → ZMod p) = Y'.card := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      Module.finrank_self, smul_eq_mul, mul_one]
  have hfin_lt :
      Module.finrank (ZMod p) (Y' → ZMod p) < Module.finrank (ZMod p) (Fin ℓ → ZMod p) := by
    rw [hfin_cod, hfin_dom]
    exact hcard
  have hnotinj : ¬ Function.Injective L := fun hinj ↦
    (LinearMap.finrank_le_finrank_of_injective hinj).not_gt hfin_lt
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨c₁, c₂, hc_eq, hc_ne⟩ := hnotinj
  let c : Fin ℓ → ZMod p := c₁ - c₂
  have hc0 : c ≠ 0 := sub_ne_zero.mpr hc_ne
  have hLc : ∀ y ∈ Y', ∑ j : Fin ℓ, c j * y ^ (j.1 + 1) = 0 := by
    intro y hy
    have hpt := congrFun hc_eq ⟨y, hy⟩
    have hsub : L c ⟨y, hy⟩ = L c₁ ⟨y, hy⟩ - L c₂ ⟨y, hy⟩ := by
      rw [map_sub]
      rfl
    rw [hpt, sub_self] at hsub
    simpa [L] using hsub
  let f : Fin (ℓ + 1) → ZMod p → ZMod p :=
    Fin.cons (fun x ↦ -(∑ j : Fin ℓ, c j) * x) (fun j x ↦ c j * x)
  refine ⟨f, ?_, ?_⟩
  · intro x y hy
    have hsum :
        f 0 x + ∑ j : Fin ℓ, f j.succ (x + y ^ (j.1 + 1)) =
          ∑ j : Fin ℓ, c j * y ^ (j.1 + 1) := by
      simp only [f, Fin.cons_zero, Fin.cons_succ, mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, neg_mul, neg_add_cancel_left]
    rw [hsum]
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · simp [zero_pow (Nat.succ_ne_zero _)]
    · exact hLc y hy'
  · have hne : ∃ j : Fin ℓ, c j ≠ 0 := by
      by_contra! hall
      exact hc0 (funext hall)
    obtain ⟨j, hj⟩ := hne
    refine ⟨j.succ, 0, 1, ?_⟩
    simp [f, hj.symm]

/-- Specialization of `exists_nontrivial_embedding_of_card_lt` to the restricted step alphabet
`stepAlphabet p M` when $2 \le M \le \ell$ and $M < p$. -/
theorem exists_nontrivial_sameChar_embedding_of_le {ℓ M p : ℕ} (hp : Nat.Prime p)
    (hM : 2 ≤ M) (hMℓ : M ≤ ℓ) (hMp : M < p) :
    ∃ f : Fin (ℓ + 1) → ZMod p → ZMod p,
      (∀ x : ZMod p, ∀ y ∈ stepAlphabet p M,
        f 0 x + ∑ j : Fin ℓ, f j.succ (x + y ^ (j.1 + 1)) = 0) ∧
      (∃ j : Fin (ℓ + 1), ∃ x₁ x₂ : ZMod p, f j x₁ ≠ f j x₂) := by
  have : Fact p.Prime := ⟨hp⟩
  let Y' : Finset (ZMod p) := (Finset.Icc 2 M).image (Nat.cast : ℕ → ZMod p)
  have h0 : (0 : ZMod p) ∉ Y' := by
    simp only [Y', Finset.mem_image, Finset.mem_Icc]
    rintro ⟨y, ⟨hy2, hyM⟩, hy0⟩
    have hdvd : p ∣ y := (ZMod.natCast_eq_zero_iff y p).mp hy0
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have hcard : Y'.card < ℓ := by
    calc Y'.card ≤ (Finset.Icc 2 M).card := Finset.card_image_le
      _ = M + 1 - 2 := Nat.card_Icc 2 M
      _ < ℓ := by omega
  have hstep : insert (0 : ZMod p) Y' = stepAlphabet p M := by
    rw [stepAlphabet_def, stepAlphabetNat_def, Finset.image_insert, Nat.cast_zero]
  obtain ⟨f, hf1, hf2⟩ :=
    exists_nontrivial_embedding_of_card_lt hp (by omega) h0 hcard
  rw [hstep] at hf1
  exact ⟨f, hf1, hf2⟩

end Sharpness

/-! ### Equal-Characteristic Elimination via $R = \mathbb{F}_p[T]/(T^p - 1)$ -/

section SameCharacteristic

private noncomputable def polyIdeal (p : ℕ) : Ideal (ZMod p)[X] :=
  Ideal.span {(Polynomial.X ^ p - 1 : (ZMod p)[X])}

private abbrev PolyQuot (p : ℕ) : Type :=
  (ZMod p)[X] ⧸ polyIdeal p

private noncomputable def tbar (p : ℕ) : PolyQuot p :=
  Ideal.Quotient.mk (polyIdeal p) Polynomial.X

private noncomputable def evalOne (p : ℕ) : PolyQuot p →+* ZMod p :=
  Ideal.Quotient.lift (polyIdeal p) (Polynomial.evalRingHom (1 : ZMod p)) (fun a ha ↦ by
    rw [polyIdeal, Ideal.mem_span_singleton] at ha
    rcases ha with ⟨q, rfl⟩
    simp)

private lemma evalOne_mk (p : ℕ) (f : (ZMod p)[X]) :
    evalOne p (Ideal.Quotient.mk (polyIdeal p) f) = f.eval 1 :=
  rfl

@[simp]
private lemma evalOne_tbar (p : ℕ) : evalOne p (tbar p) = 1 := by
  dsimp [tbar]
  rw [evalOne_mk]
  simp

@[simp]
private lemma evalOne_algebraMap (p : ℕ) (c : ZMod p) :
    evalOne p (algebraMap (ZMod p) (PolyQuot p) c) = c := by
  rw [IsScalarTower.algebraMap_apply (ZMod p) (ZMod p)[X] (PolyQuot p),
    Polynomial.algebraMap_eq, Ideal.Quotient.algebraMap_eq, evalOne_mk,
    Polynomial.eval_C]

private lemma tbar_sub_one_pow {p : ℕ} (hp : Nat.Prime p) :
    (tbar p - 1) ^ p = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hchar : CharP (ZMod p)[X] p := Polynomial.charP
  have hpow : (Polynomial.X - 1 : (ZMod p)[X]) ^ p = Polynomial.X ^ p - 1 := by
    rw [sub_pow_char, one_pow]
  have hmk : tbar p - 1 = Ideal.Quotient.mk (polyIdeal p) (Polynomial.X - 1) := by
    simp [tbar]
  rw [hmk, ← map_pow, hpow, Ideal.Quotient.eq_zero_iff_mem, polyIdeal]
  exact Ideal.subset_span (Set.mem_singleton _)

private lemma exists_decomp_tbar_sub_one {p : ℕ} (F : PolyQuot p) :
    ∃ G : PolyQuot p,
      F = algebraMap (ZMod p) (PolyQuot p) (evalOne p F) + (tbar p - 1) * G := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective F
  have hdvd : Polynomial.X - 1 ∣ f - Polynomial.C (f.eval 1) := by
    simpa using (Polynomial.X_sub_C_dvd_sub_C_eval (a := (1 : ZMod p)) (p := f))
  rcases hdvd with ⟨g, hg⟩
  refine ⟨Ideal.Quotient.mk (polyIdeal p) g, ?_⟩
  have hf : f = Polynomial.C (f.eval 1) + (Polynomial.X - 1) * g := eq_add_of_sub_eq' hg
  have hC : Ideal.Quotient.mk (polyIdeal p) (Polynomial.C (f.eval 1)) =
      algebraMap (ZMod p) (PolyQuot p) (f.eval 1) := by
    rw [IsScalarTower.algebraMap_apply (ZMod p) (ZMod p)[X] (PolyQuot p),
      Polynomial.algebraMap_eq, Ideal.Quotient.algebraMap_eq]
  rw [evalOne_mk]
  conv_lhs => rw [hf, map_add, map_mul, hC]
  simp [tbar]

private lemma isUnit_iff_evalOne_ne_zero {p : ℕ} (hp : Nat.Prime p) (F : PolyQuot p) :
    IsUnit F ↔ evalOne p F ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hF h0
    obtain ⟨G, hG⟩ := exists_decomp_tbar_sub_one F
    rw [h0, map_zero, zero_add] at hG
    have hFp : F ^ p = 0 := by
      rw [hG, mul_pow, tbar_sub_one_pow hp, zero_mul]
    have hunit0 : IsUnit (0 : PolyQuot p) := hFp ▸ hF.pow p
    have hunitZ : IsUnit (0 : ZMod p) := by
      simpa using hunit0.map (evalOne p)
    exact not_isUnit_zero hunitZ
  · intro hne
    obtain ⟨G, hG⟩ := exists_decomp_tbar_sub_one F
    set c := evalOne p F
    set N : PolyQuot p := algebraMap (ZMod p) (PolyQuot p) c⁻¹ * (tbar p - 1) * G
    have hNp : N ^ p = 0 := by
      have hN : N = (algebraMap (ZMod p) (PolyQuot p) c⁻¹ * G) * (tbar p - 1) := by ring
      rw [hN, mul_pow, tbar_sub_one_pow hp, mul_zero]
    have hinv : (1 + N) * (∑ i ∈ Finset.range p, (-N) ^ i) = 1 := by
      have hgeom := geom_sum_mul_neg (-N) p
      rw [sub_neg_eq_add] at hgeom
      have hnegN : (-N) ^ p = 0 := by
        rw [neg_pow, hNp, mul_zero]
      rw [hnegN, sub_zero, mul_comm] at hgeom
      exact hgeom
    have hu1 : IsUnit (1 + N) := isUnit_iff_exists_inv.mpr ⟨_, hinv⟩
    have huc : IsUnit (algebraMap (ZMod p) (PolyQuot p) c) :=
      (Ne.isUnit hne).map (algebraMap (ZMod p) (PolyQuot p))
    have hprod : F = algebraMap (ZMod p) (PolyQuot p) c * (1 + N) := by
      rw [hG]
      have hcc : algebraMap (ZMod p) (PolyQuot p) c *
          algebraMap (ZMod p) (PolyQuot p) c⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hne, map_one]
      calc algebraMap (ZMod p) (PolyQuot p) c + (tbar p - 1) * G
          = algebraMap (ZMod p) (PolyQuot p) c +
              (algebraMap (ZMod p) (PolyQuot p) c *
                algebraMap (ZMod p) (PolyQuot p) c⁻¹) * ((tbar p - 1) * G) := by
              rw [hcc, one_mul]
        _ = algebraMap (ZMod p) (PolyQuot p) c * (1 + N) := by
              dsimp [N]
              ring
    rw [hprod]
    exact huc.mul hu1

private noncomputable def evalTrans (p : ℕ) :
    (ZMod p)[X] →+* Module.End (ZMod p) (ZMod p → ZMod p) :=
  (Polynomial.aeval (transOpLinear p (ZMod p))).toRingHom

private noncomputable def actionAlg (p : ℕ) [NeZero p] :
    PolyQuot p →+* Module.End (ZMod p) (ZMod p → ZMod p) :=
  Ideal.Quotient.lift (polyIdeal p) (evalTrans p) (fun a ha ↦ by
    rw [polyIdeal, Ideal.mem_span_singleton] at ha
    rcases ha with ⟨q, rfl⟩
    have hTp : (transOpLinear p (ZMod p)) ^ p = 1 := by
      ext h x
      simp
    simp [evalTrans, hTp])

private lemma actionAlg_tbar (p : ℕ) [NeZero p] :
    actionAlg p (tbar p) = transOpLinear p (ZMod p) := by
  simp [actionAlg, tbar, evalTrans]

private noncomputable def bEntry (p y j : ℕ) : PolyQuot p :=
  ∑ i ∈ Finset.range (y ^ j), tbar p ^ i

private lemma bEntry_mul_tbar_sub_one (p y j : ℕ) :
    bEntry p y j * (tbar p - 1) = tbar p ^ (y ^ j) - 1 :=
  geom_sum_mul (tbar p) (y ^ j)

private lemma evalOne_bEntry (p y j : ℕ) :
    evalOne p (bEntry p y j) = (y : ZMod p) ^ j := by
  simp [bEntry, map_sum, map_pow]

private noncomputable def sameCharMatrix (ℓ p : ℕ) :
    Matrix (Fin ℓ) (Fin ℓ) (PolyQuot p) :=
  Matrix.of fun r j ↦ bEntry p (r.1 + 2) (j.1 + 1)

private lemma evalOne_det_sameCharMatrix (ℓ p : ℕ) :
    evalOne p (sameCharMatrix ℓ p).det =
      (∏ r : Fin ℓ, (r.1 + 2 : ZMod p)) *
        (∏ r : Fin ℓ, ∏ s > r, ((s.1 + 2 : ZMod p) - (r.1 + 2 : ZMod p))) := by
  let v : Fin ℓ → ZMod p := fun r ↦ (r.1 + 2 : ZMod p)
  have hmap :
      (evalOne p).mapMatrix (sameCharMatrix ℓ p) =
        Matrix.diagonal v * Matrix.vandermonde v := by
    ext r j
    simp [sameCharMatrix, evalOne_bEntry, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.vandermonde_apply, v, pow_succ']
  rw [RingHom.map_det, hmap, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_vandermonde]

private lemma isUnit_det_sameCharMatrix {ℓ M p : ℕ} (hp : Nat.Prime p)
    (hℓM : ℓ + 1 ≤ M) (hMp : M < p) :
    IsUnit (sameCharMatrix ℓ p).det := by
  have : Fact p.Prime := ⟨hp⟩
  rw [isUnit_iff_evalOne_ne_zero hp, evalOne_det_sameCharMatrix]
  refine mul_ne_zero ?_ ?_
  · rw [Finset.prod_ne_zero_iff]
    intro r _
    have hr0 : 0 < r.1 + 2 := by omega
    have hrp : r.1 + 2 < p := by omega
    intro hzero
    have hdvd : p ∣ r.1 + 2 := (ZMod.natCast_eq_zero_iff (r.1 + 2) p).mp (by simpa using hzero)
    exact absurd (Nat.le_of_dvd hr0 hdvd) (not_le_of_gt hrp)
  · rw [Finset.prod_ne_zero_iff]
    intro r _
    rw [Finset.prod_ne_zero_iff]
    intro s hs
    have hrs : r < s := Finset.mem_Ioi.mp hs
    have hdiff : ((s.1 + 2 : ZMod p) - (r.1 + 2 : ZMod p)) = ((s.1 - r.1 : ℕ) : ZMod p) := by
      have hle : r.1 ≤ s.1 := hrs.le
      have hcast : (s.1 : ZMod p) = ((s.1 - r.1 : ℕ) : ZMod p) + (r.1 : ZMod p) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel hle]
      rw [hcast]
      ring
    rw [hdiff]
    have hd0 : 0 < s.1 - r.1 := Nat.sub_pos_of_lt hrs
    have hdp : s.1 - r.1 < p := by omega
    intro hzero
    have hdvd : p ∣ s.1 - r.1 := (ZMod.natCast_eq_zero_iff (s.1 - r.1) p).mp hzero
    exact absurd (Nat.le_of_dvd hd0 hdvd) (not_le_of_gt hdp)

/-- **Lemma `lem:sameChar`**: if $\ell \ge 1$, $M \ge \ell + 1$, and $p > M$ is prime, then any
maps $f_0, \dots, f_\ell : \mathbb{F}_p \to \mathbb{F}_p$ satisfying
$f_0(x) + \sum_{j=1}^\ell f_j(x + y^j) = 0$ for all $x \in \mathbb{F}_p$ and
$y \in \{0, 2, \dots, M\}$ are all constant. -/
theorem sameChar_constant {ℓ M p : ℕ} (hp : Nat.Prime p) (_hℓ : 1 ≤ ℓ)
    (hℓM : ℓ + 1 ≤ M) (hMp : M < p)
    (f : Fin (ℓ + 1) → ZMod p → ZMod p)
    (hf : ∀ x : ZMod p, ∀ y ∈ stepAlphabetNat M,
      f 0 x + ∑ j : Fin ℓ, f j.succ (x + (y : ZMod p) ^ (j.1 + 1)) = 0) :
    ∀ j : Fin (ℓ + 1), ∀ x₁ x₂ : ZMod p, f j x₁ = f j x₂ := by
  have : Fact p.Prime := ⟨hp⟩
  have hy0 : ∀ x : ZMod p, f 0 x + ∑ j : Fin ℓ, f j.succ x = 0 := by
    intro x
    simpa [zero_pow (Nat.succ_ne_zero _)] using hf x 0 (zero_mem_stepAlphabetNat M)
  have hdiff : ∀ y ∈ Finset.Icc 2 M, ∀ x : ZMod p,
      ∑ j : Fin ℓ, (f j.succ (x + (y : ZMod p) ^ (j.1 + 1)) - f j.succ x) = 0 := by
    intro y hy x
    have hyM : y ∈ stepAlphabetNat M :=
      mem_stepAlphabetNat_iff.mpr (Or.inr (Finset.mem_Icc.mp hy))
    have hsub := congrArg₂ (· - ·) (hf x y hyM) (hy0 x)
    rw [sub_self] at hsub
    rw [Finset.sum_sub_distrib]
    calc (∑ j : Fin ℓ, f j.succ (x + (y : ZMod p) ^ (j.1 + 1))) - ∑ j : Fin ℓ, f j.succ x
        = (f 0 x + ∑ j : Fin ℓ, f j.succ (x + (y : ZMod p) ^ (j.1 + 1))) -
            (f 0 x + ∑ j : Fin ℓ, f j.succ x) := by ring
      _ = 0 := hsub
  let instMod : Module (PolyQuot p) (ZMod p → ZMod p) :=
    Module.compHom (ZMod p → ZMod p) (actionAlg p)
  let g : Fin ℓ → (ZMod p → ZMod p) := fun j ↦ (tbar p - 1) • f j.succ
  have hact_tbar_pow (m : ℕ) (h : ZMod p → ZMod p) (x : ZMod p) :
      ((tbar p ^ m) • h) x = h (x + m) := by
    change (actionAlg p (tbar p ^ m) h) x = h (x + m)
    rw [map_pow, actionAlg_tbar, transOpLinear_pow_apply]
  have hact_diff (m : ℕ) (h : ZMod p → ZMod p) (x : ZMod p) :
      ((tbar p ^ m - 1) • h) x = h (x + m) - h x := by
    rw [sub_smul, one_smul]
    simp [hact_tbar_pow]
  have hBg : ∀ r : Fin ℓ, ∑ j : Fin ℓ, sameCharMatrix ℓ p r j • g j = 0 := by
    intro r
    ext x
    have hr_mem : r.1 + 2 ∈ Finset.Icc 2 M := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hsum_eq :
        (∑ j : Fin ℓ, sameCharMatrix ℓ p r j • g j) x =
          ∑ j : Fin ℓ,
            (f j.succ (x + ((r.1 + 2 : ℕ) : ZMod p) ^ (j.1 + 1)) - f j.succ x) := by
      simp only [Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [sameCharMatrix, g]
      rw [smul_smul, bEntry_mul_tbar_sub_one, hact_diff, Nat.cast_pow]
    rw [hsum_eq, hdiff (r.1 + 2) hr_mem x, Pi.zero_apply]
  have hunit : IsUnit (sameCharMatrix ℓ p).det := isUnit_det_sameCharMatrix hp hℓM hMp
  have hg_zero : ∀ k : Fin ℓ, g k = 0 := by
    intro k
    have hdetg : (sameCharMatrix ℓ p).det • g k = 0 := by
      have hadj := Matrix.adjugate_mul (sameCharMatrix ℓ p)
      calc (sameCharMatrix ℓ p).det • g k
          = ∑ j : Fin ℓ,
              ((sameCharMatrix ℓ p).det • (1 : Matrix (Fin ℓ) (Fin ℓ) (PolyQuot p))) k j •
                g j := by
              simp [Matrix.one_apply]
        _ = ∑ j : Fin ℓ,
              ((sameCharMatrix ℓ p).adjugate * sameCharMatrix ℓ p) k j • g j := by
              rw [hadj]
        _ = ∑ r : Fin ℓ, (sameCharMatrix ℓ p).adjugate k r •
              ∑ j : Fin ℓ, sameCharMatrix ℓ p r j • g j := by
              simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
              exact Finset.sum_comm
        _ = 0 := by simp [hBg]
    obtain ⟨u, hu⟩ := hunit
    calc g k = ((u⁻¹ : (PolyQuot p)ˣ) : PolyQuot p) • ((u : PolyQuot p) • g k) := by
          rw [smul_smul, Units.inv_mul, one_smul]
      _ = ((u⁻¹ : (PolyQuot p)ˣ) : PolyQuot p) • ((sameCharMatrix ℓ p).det • g k) := by
          rw [hu]
      _ = 0 := by rw [hdetg, smul_zero]
  have hsucc_const : ∀ j : Fin ℓ, ∀ x : ZMod p, f j.succ x = f j.succ 0 := by
    intro j x
    have hstep : ∀ z : ZMod p, f j.succ (z + 1) = f j.succ z := by
      intro z
      have h0 := congrFun (hg_zero j) z
      have h1 : g j z = f j.succ (z + 1) - f j.succ z := by
        simpa [g] using hact_diff 1 (f j.succ) z
      rw [h1, Pi.zero_apply] at h0
      exact sub_eq_zero.mp h0
    have hnat : ∀ n : ℕ, f j.succ (n : ZMod p) = f j.succ 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ, hstep, ih]
    rw [← ZMod.natCast_zmod_val x]
    exact hnat x.val
  intro j x₁ x₂
  refine Fin.cases ?_ ?_ j
  · have h0x (x : ZMod p) : f 0 x = -∑ k : Fin ℓ, f k.succ 0 := by
      have hx := hy0 x
      have hsum : ∑ k : Fin ℓ, f k.succ x = ∑ k : Fin ℓ, f k.succ 0 :=
        Finset.sum_congr rfl fun k _ ↦ hsucc_const k x
      rw [hsum] at hx
      exact eq_neg_of_add_eq_zero_left hx
    rw [h0x x₁, h0x x₂]
  · intro k
    rw [hsucc_const k x₁, hsucc_const k x₂]

/-- Version of `sameChar_constant` stated directly over `stepAlphabet p M`. -/
theorem sameChar_constant_of_stepAlphabet {ℓ M p : ℕ} (hp : Nat.Prime p) (hℓ : 1 ≤ ℓ)
    (hℓM : ℓ + 1 ≤ M) (hMp : M < p)
    (f : Fin (ℓ + 1) → ZMod p → ZMod p)
    (hf : ∀ x : ZMod p, ∀ y ∈ stepAlphabet p M,
      f 0 x + ∑ j : Fin ℓ, f j.succ (x + y ^ (j.1 + 1)) = 0) :
    ∀ j : Fin (ℓ + 1), ∀ x₁ x₂ : ZMod p, f j x₁ = f j x₂ :=
  sameChar_constant hp hℓ hℓM hMp f
    (fun x y hy ↦ hf x (y : ZMod p) (mem_stepAlphabet_iff.mpr ⟨y, hy, rfl⟩))

/-- Version of `sameChar_constant` stated on `progSupport (ℓ + 1) M p`. -/
theorem sameChar_constant_of_progSupport {ℓ M p : ℕ} (hp : Nat.Prime p) (hℓ : 1 ≤ ℓ)
    (hℓM : ℓ + 1 ≤ M) (hMp : M < p)
    (f : Fin (ℓ + 1) → ZMod p → ZMod p)
    (hf : ∀ v ∈ progSupport (ℓ + 1) M p, ∑ j : Fin (ℓ + 1), f j (v j) = 0) :
    ∀ j : Fin (ℓ + 1), ∀ x₁ x₂ : ZMod p, f j x₁ = f j x₂ := by
  refine sameChar_constant hp hℓ hℓM hMp f fun x y hy ↦ ?_
  have hv : tupleOfStep (ℓ + 1) x y ∈ progSupport (ℓ + 1) M p :=
    mem_progSupport_iff.mpr ⟨x, y, hy, rfl⟩
  have hsum := hf (tupleOfStep (ℓ + 1) x y) hv
  rw [Fin.sum_univ_succ, tupleOfStep_zero] at hsum
  simpa [tupleOfStep_of_ne_zero] using hsum

end SameCharacteristic

end Papers.arxiv_2610_12831
