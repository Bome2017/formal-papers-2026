module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawid E. Kędzierski., Piotr Krasoń,
   "Duality for t- modules: The Difficult Cases", arXiv:2606.14399,
   https://arxiv.org/abs/2606.14399. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14399.DoubleDualConj
public import Papers.arxiv_2606_14399.DoubleDualReduce

import Mathlib.Data.Matrix.Mul

/-!
# Algorithm 3 (`DoubleDualBiderivation`) and Congruence Specification

This module formalizes Algorithm 3 (`DoubleDualBiderivation`, `DDC.tex:573-628`) computing
${\delta^\vee}^\vee$ from an upper-block dual biderivation $\Delta$, together with its
$\mathbb{F}_q$-linearity, base-change compatibility, and congruence specification modulo
$\mathrm{Der}_{\mathrm{in}}(\psi_{1,L}^\vee, C_L)$.

## Main declarations

* `Papers.arxiv_2606_14399.dblDualInitRow`,
  `Papers.arxiv_2606_14399.dblDualBideriv`,
  `Papers.arxiv_2606_14399.dblDualFromUpper`,
  `Papers.arxiv_2606_14399.dblDualBideriv_baseChange`,
  `Papers.arxiv_2606_14399.dblDualBideriv_spec`,
  `Papers.arxiv_2606_14399.dblDualBideriv_eq_of_infinite`,
  `Papers.arxiv_2606_14399.dblDualBideriv_unique_of_inner`

## Source correspondence

* `DDC.tex:573-628`: `dblDualInitRow`, `dblDualBideriv`, `dblDualFromUpper`,
  `dblDualBideriv_spec`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_14399

open Matrix DrinfeldModular TauCeti.OreExtension

universe u v w

section DoubleDualAlgo

variable {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K]

private lemma evalLinearHom_X_pow_A (L : Type w) [CommRing L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] (n : ℕ) (x : L) :
    evalLinearHom F K L (X ^ n) x = x ^ (Nat.card F ^ n) := by
  induction n with | zero => simp | succ k ih =>
    rw [pow_succ', map_mul]; change evalLinearHom F K L X (evalLinearHom F K L (X ^ k) x) = _
    rw [evalLinearHom_X, ih, pow_succ, pow_mul]

private lemma evalLinearHom_C_mul_A (L : Type w) [CommRing L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] (a : K) (p : FrobeniusSkewPoly F K) (x : L) :
    evalLinearHom F K L (C a * p) x = algebraMap K L a * evalLinearHom F K L p x := by
  rw [map_mul, mul_apply_eq_comp, evalLinearHom_C]

private lemma bc_rank_lc_A {θ : K} (ψ : DrinfeldModule F K θ) {L : Type w} [Field L] [Algebra F L]
    (f : K →ₐ[F] L) (hpos : 0 < (baseChangeAlgHom F K f ψ.atT).natDegree) :
    (ψ.baseChange f hpos).rank = ψ.rank ∧ (ψ.baseChange f hpos).leadCoeff = f ψ.leadCoeff :=
  ⟨by rw [DrinfeldModule.rank_def, DrinfeldModule.baseChange_atT, natDegree_baseChangeAlgHom,
      ← DrinfeldModule.rank_def],
   by rw [DrinfeldModule.leadCoeff_def, DrinfeldModule.baseChange_atT, leadingCoeff_def,
      natDegree_baseChangeAlgHom, coeff_baseChangeAlgHom, ← leadingCoeff_def,
      ← DrinfeldModule.leadCoeff_def]⟩

/-- Symbolic initial row `-V_{r₂}(c^{(1)} b_{r₂}^{(1)}) * Δ` in Algorithm 3 (`DDC.tex:597-602`). -/
def dblDualInitRow {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F K)) :
    Fin (ψ₁.rank - 1) → ℕ →₀ FrobeniusSkewPoly F K := fun j ↦
  let N := Finset.univ.sup fun i : Fin (ψ₂.rank - 1) ↦ (Δ i j).natDegree
  Finsupp.onFinset (Finset.range (N + 1))
    (fun n ↦ -∑ i : Fin (ψ₂.rank - 1),
      C (frobPow F K (i.1 + 1) ψ₂.leadCoeff * (Δ i j).coeff n) * X ^ (i.1 + 1))
    (fun n hne ↦ by
      by_contra hn; apply hne; rw [Finset.mem_range, Nat.lt_succ_iff] at hn
      have h0 : ∀ i : Fin (ψ₂.rank - 1), (Δ i j).coeff n = 0 := fun i ↦
        coeff_eq_zero_of_natDegree_lt ((Finset.le_sup (f := fun i ↦ (Δ i j).natDegree)
          (Finset.mem_univ i)).trans_lt (Nat.not_le.mp hn))
      simp [h0])

@[simp] theorem dblDualInitRow_apply {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F K))
    (j : Fin (ψ₁.rank - 1)) (n : ℕ) :
    dblDualInitRow ψ₁ ψ₂ Δ j n = -∑ i : Fin (ψ₂.rank - 1),
      C (frobPow F K (i.1 + 1) ψ₂.leadCoeff * (Δ i j).coeff n) * X ^ (i.1 + 1) := by
  let N := Finset.univ.sup fun i : Fin (ψ₂.rank - 1) ↦ (Δ i j).natDegree
  let g : ℕ → FrobeniusSkewPoly F K := fun m ↦
    -∑ i : Fin (ψ₂.rank - 1), C (frobPow F K (i.1 + 1) ψ₂.leadCoeff * (Δ i j).coeff m) *
      X ^ (i.1 + 1)
  have hg : ∀ m, g m ≠ 0 → m ∈ Finset.range (N + 1) := fun m hne ↦ by
    by_contra hn; apply hne; rw [Finset.mem_range, Nat.lt_succ_iff] at hn
    have h0 : ∀ i : Fin (ψ₂.rank - 1), (Δ i j).coeff m = 0 := fun i ↦
      coeff_eq_zero_of_natDegree_lt ((Finset.le_sup (f := fun i ↦ (Δ i j).natDegree)
        (Finset.mem_univ i)).trans_lt (Nat.not_le.mp hn))
    simp [g, h0]
  exact Finsupp.onFinset_apply (s := Finset.range (N + 1)) (f := g) (hf := hg) (a := n)

theorem diffConst_dblDualInitRow {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F K))
    (j : Fin (ψ₁.rank - 1)) (n : ℕ) :
    diffConstAlgHom F K (dblDualInitRow ψ₁ ψ₂ Δ j n) = 0 := by
  rw [dblDualInitRow_apply, map_neg, map_sum]; simp [map_mul, map_pow, diffConstAlgHom_X]

private lemma dblDualInitRow_zero_deg {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F K))
    (hΔ : ∀ i j, diffConstAlgHom F K (Δ i j) = 0) (j : Fin (ψ₁.rank - 1)) :
    dblDualInitRow ψ₁ ψ₂ Δ j 0 = 0 := by
  rw [dblDualInitRow_apply]; simp [← diffConstAlgHom_eq_coeff_zero, hΔ]

theorem dblDualInitRow_eval {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F K))
    (L : Type w) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L] (c : L) :
    interpRow (F := F) (K := K) L (dblDualInitRow ψ₁ ψ₂ Δ) c =
      -(rowV F ψ₂.rank (c ^ Nat.card F * Algebra.algHom F K L (frobPow F K 1 ψ₂.leadCoeff)) 0 *
        Δ.map (baseChangeAlgHom F K (Algebra.algHom F K L))) := by
  refine Matrix.ext fun i j ↦ TauCeti.OreExtension.ext fun n ↦ ?_; fin_cases i
  rw [interpRow_apply, coeff_interpSymb, dblDualInitRow_apply, Matrix.neg_apply, coeff_neg,
    Matrix.mul_apply, finsetSum_coeff]
  simp only [map_neg, map_sum, LinearMap.neg_apply, LinearMap.sum_apply, neg_inj]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have ha : ∀ a : K, Algebra.algHom F K L a = algebraMap K L a := fun _ ↦ rfl
  rw [evalLinearHom_C_mul_A, evalLinearHom_X_pow_A, rowV_apply, pow_zero, mul_one,
    Matrix.map_apply, TauCeti.OreExtension.coeff_C_mul, coeff_baseChangeAlgHom, map_mul,
    frobPow_apply, frobPow_apply (F := F) (K := L), frobPow_apply (F := F) (K := K), mul_pow,
    pow_one, ha, ha, ← pow_mul, ← pow_succ', map_pow, map_pow, ← pow_mul, ← pow_succ']
  ring

theorem dblDualInitRow_baseChange {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    {L : Type w} [Field L] [Algebra F L] (f : K →ₐ[F] L)
    (hpos₁ : 0 < (baseChangeAlgHom F K f ψ₁.atT).natDegree)
    (hpos₂ : 0 < (baseChangeAlgHom F K f ψ₂.atT).natDegree)
    (Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F K)) :
    let ψ₁' := ψ₁.baseChange f hpos₁
    let ψ₂' := ψ₂.baseChange f hpos₂
    let hrk₁ : ψ₁'.rank - 1 = ψ₁.rank - 1 := by
      rw [DrinfeldModule.rank_def, DrinfeldModule.baseChange_atT, natDegree_baseChangeAlgHom,
        ← DrinfeldModule.rank_def]
    let hrk₂ : ψ₂'.rank - 1 = ψ₂.rank - 1 := by
      rw [DrinfeldModule.rank_def, DrinfeldModule.baseChange_atT, natDegree_baseChangeAlgHom,
        ← DrinfeldModule.rank_def]
    let Δ' : Matrix (Fin (ψ₂'.rank - 1)) (Fin (ψ₁'.rank - 1)) (FrobeniusSkewPoly F L) :=
      Matrix.of fun i j ↦ baseChangeAlgHom F K f (Δ (Fin.cast hrk₂ i) (Fin.cast hrk₁ j))
    dblDualInitRow ψ₁' ψ₂' Δ' =
      fun j ↦ (dblDualInitRow ψ₁ ψ₂ Δ (Fin.cast hrk₁ j)).mapRange
        (baseChangeAlgHom F K f) (map_zero _) := by
  intro ψ₁' ψ₂' hrk₁ hrk₂ Δ'
  have hlc₂ : ψ₂'.leadCoeff = f ψ₂.leadCoeff := (bc_rank_lc_A ψ₂ f hpos₂).2
  ext j n m; simp only [dblDualInitRow_apply, Finsupp.mapRange_apply, map_neg, map_sum, Δ',
    Matrix.of_apply, coeff_baseChangeAlgHom, coeff_neg]
  congr 1; simp only [finsetSum_coeff]
  refine Fintype.sum_equiv (Fin.castOrderIso hrk₂).toEquiv
    (fun i ↦ (C (frobPow F L (i.1 + 1) ψ₂'.leadCoeff *
      f ((Δ (Fin.cast hrk₂ i) (Fin.cast hrk₁ j)).coeff n)) *
        (X : FrobeniusSkewPoly F L) ^ (i.1 + 1)).coeff m)
    (fun i ↦ (baseChangeAlgHom F K f
      (C (frobPow F K (i.1 + 1) ψ₂.leadCoeff * (Δ i (Fin.cast hrk₁ j)).coeff n) *
        (X : FrobeniusSkewPoly F K) ^ (i.1 + 1))).coeff m)
    fun i ↦ ?_
  simp [hlc₂, frobPow_apply, map_pow, map_mul, baseChangeAlgHom_C, baseChangeAlgHom_X]

/-- Algorithm 3 (`DoubleDualBiderivation`, `DDC.tex:573-624`): given Drinfeld modules
$\psi_1, \psi_2$ of rank $\ge 2$ and $\Delta \in \mathrm{Mat}_{(r_2-1)\times(r_1-1)}(K\{\tau\})$,
returns $\delta^{\vee\vee} \in K\{\tau\}$ for the double dual of
$\Upsilon(\psi_1, \psi_2, \Delta)$. -/
def dblDualBideriv {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F K)) :
    FrobeniusSkewPoly F K :=
  if 2 ≤ ψ₁.rank ∧ 2 ≤ ψ₂.rank then reduceModDualDrinfeld ψ₁ (dblDualInitRow ψ₁ ψ₂ Δ) else 0

/-- The double-dual triangular $t$-module built by Algorithm 3 from upper block `Δ`. -/
def dblDualFromUpper {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F K)) :
    TModule F K θ 2 :=
  triangularTModule F K (dblDualDrinfeld ψ₁) (dblDualDrinfeld ψ₂) (dblDualBideriv ψ₁ ψ₂ Δ)

theorem dblDualFromUpper_def {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F K)) :
    dblDualFromUpper ψ₁ ψ₂ Δ =
      triangularTModule F K (dblDualDrinfeld ψ₁) (dblDualDrinfeld ψ₂)
        (dblDualBideriv ψ₁ ψ₂ Δ) := by
  rfl

@[simp, grind =]
theorem dblDualFromUpper_atT {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F K)) :
    (dblDualFromUpper ψ₁ ψ₂ Δ).atT =
      !![(dblDualDrinfeld ψ₂).atT, 0;
        dblDualBideriv ψ₁ ψ₂ Δ, (dblDualDrinfeld ψ₁).atT] := by
  simp [dblDualFromUpper]

theorem diffConst_dblDualBideriv {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F K)) :
    diffConstAlgHom F K (dblDualBideriv ψ₁ ψ₂ Δ) = 0 := by
  dsimp [dblDualBideriv]; split_ifs
  · exact diffConst_reduceModDualDrinfeld ψ₁ _ (diffConst_dblDualInitRow ψ₁ ψ₂ Δ)
  · simp

private def dblDualBiderivHom {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) :
    Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F K) →ₗ[F]
      FrobeniusSkewPoly F K where
  toFun := dblDualBideriv ψ₁ ψ₂
  map_add' Δ₁ Δ₂ := by
    have hinit : dblDualInitRow ψ₁ ψ₂ (Δ₁ + Δ₂) =
        dblDualInitRow ψ₁ ψ₂ Δ₁ + dblDualInitRow ψ₁ ψ₂ Δ₂ :=
      funext fun j ↦ Finsupp.ext fun n ↦ by
        simp only [dblDualInitRow_apply, Matrix.add_apply, coeff_add, mul_add, C.map_add, add_mul,
          Finset.sum_add_distrib, Pi.add_apply, Finsupp.coe_add]; abel
    dsimp [dblDualBideriv]; split_ifs <;> [rw [hinit, reduceModDualDrinfeld_add]; simp]
  map_smul' c Δ := by
    have hinit : dblDualInitRow ψ₁ ψ₂ (c • Δ) = c • dblDualInitRow ψ₁ ψ₂ Δ :=
      funext fun j ↦ Finsupp.ext fun n ↦ by
        simp only [dblDualInitRow_apply, Matrix.smul_apply, coeff_smul, Pi.smul_apply,
          Finsupp.coe_smul, smul_neg, Finset.smul_sum, mul_smul_comm, C.map_smul, smul_mul_assoc]
    dsimp [dblDualBideriv]; split_ifs <;> [rw [hinit, reduceModDualDrinfeld_smul]; simp]

@[simp] theorem dblDualBideriv_zero {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) :
    dblDualBideriv ψ₁ ψ₂ 0 = 0 := (dblDualBiderivHom ψ₁ ψ₂).map_zero
theorem dblDualBideriv_add {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (Δ₁ Δ₂ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F K)) :
    dblDualBideriv ψ₁ ψ₂ (Δ₁ + Δ₂) = dblDualBideriv ψ₁ ψ₂ Δ₁ + dblDualBideriv ψ₁ ψ₂ Δ₂ :=
  (dblDualBiderivHom ψ₁ ψ₂).map_add Δ₁ Δ₂
@[simp] theorem dblDualBideriv_neg {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F K)) :
    dblDualBideriv ψ₁ ψ₂ (-Δ) = -dblDualBideriv ψ₁ ψ₂ Δ := (dblDualBiderivHom ψ₁ ψ₂).map_neg Δ
theorem dblDualBideriv_sub {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (Δ₁ Δ₂ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F K)) :
    dblDualBideriv ψ₁ ψ₂ (Δ₁ - Δ₂) = dblDualBideriv ψ₁ ψ₂ Δ₁ - dblDualBideriv ψ₁ ψ₂ Δ₂ :=
  (dblDualBiderivHom ψ₁ ψ₂).map_sub Δ₁ Δ₂
theorem dblDualBideriv_smul {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) (c : F)
    (Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F K)) :
    dblDualBideriv ψ₁ ψ₂ (c • Δ) = c • dblDualBideriv ψ₁ ψ₂ Δ :=
  (dblDualBiderivHom ψ₁ ψ₂).map_smul c Δ
theorem dblDualBideriv_sum {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) {ι : Type*} (s : Finset ι)
    (Δ : ι → Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F K)) :
    dblDualBideriv ψ₁ ψ₂ (∑ i ∈ s, Δ i) = ∑ i ∈ s, dblDualBideriv ψ₁ ψ₂ (Δ i) :=
  map_sum (dblDualBiderivHom ψ₁ ψ₂) Δ s

theorem dblDualBideriv_baseChange {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    {L : Type w} [Field L] [Algebra F L] (f : K →ₐ[F] L)
    (hpos₁ : 0 < (baseChangeAlgHom F K f ψ₁.atT).natDegree)
    (hpos₂ : 0 < (baseChangeAlgHom F K f ψ₂.atT).natDegree)
    (Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F K)) :
    let ψ₁' := ψ₁.baseChange f hpos₁
    let ψ₂' := ψ₂.baseChange f hpos₂
    let hrk₁ : ψ₁'.rank - 1 = ψ₁.rank - 1 := by
      rw [DrinfeldModule.rank_def, DrinfeldModule.baseChange_atT, natDegree_baseChangeAlgHom,
        ← DrinfeldModule.rank_def]
    let hrk₂ : ψ₂'.rank - 1 = ψ₂.rank - 1 := by
      rw [DrinfeldModule.rank_def, DrinfeldModule.baseChange_atT, natDegree_baseChangeAlgHom,
        ← DrinfeldModule.rank_def]
    let Δ' : Matrix (Fin (ψ₂'.rank - 1)) (Fin (ψ₁'.rank - 1)) (FrobeniusSkewPoly F L) :=
      Matrix.of fun i j ↦ baseChangeAlgHom F K f (Δ (Fin.cast hrk₂ i) (Fin.cast hrk₁ j))
    dblDualBideriv ψ₁' ψ₂' Δ' = baseChangeAlgHom F K f (dblDualBideriv ψ₁ ψ₂ Δ) := by
  intro ψ₁' ψ₂' hrk₁ hrk₂ Δ'
  obtain ⟨hrk₁', _⟩ := bc_rank_lc_A ψ₁ f hpos₁; obtain ⟨hrk₂', _⟩ := bc_rank_lc_A ψ₂ f hpos₂
  by_cases h : 2 ≤ ψ₁.rank ∧ 2 ≤ ψ₂.rank
  · have h' : 2 ≤ ψ₁'.rank ∧ 2 ≤ ψ₂'.rank := ⟨hrk₁' ▸ h.1, hrk₂' ▸ h.2⟩
    simp only [dblDualBideriv, h.1, h.2, h'.1, h'.2, and_self, ↓reduceIte]
    rw [dblDualInitRow_baseChange, reduceModDualDrinfeld_baseChange]
  · have h' : ¬ (2 ≤ ψ₁'.rank ∧ 2 ≤ ψ₂'.rank) := fun ⟨a, b⟩ ↦ h ⟨hrk₁' ▸ a, hrk₂' ▸ b⟩
    simp [dblDualBideriv, h, h']

/-- Exact inner-biderivation specification of `dblDualBideriv` over any extension `L / K`. -/
theorem dblDualBideriv_spec {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (hr₁ : 2 ≤ ψ₁.rank) (hr₂ : 2 ≤ ψ₂.rank)
    (Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F K))
    (hΔ : ∀ i j, diffConstAlgHom F K (Δ i j) = 0)
    (L : Type w) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L] (c : L) :
    ∃ U : Matrix (Fin 1) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F L),
      -(rowV F ψ₂.rank (c ^ Nat.card F * Algebra.algHom F K L (frobPow F K 1 ψ₂.leadCoeff)) 0 *
          Δ.map (baseChangeAlgHom F K (Algebra.algHom F K L))) -
        Matrix.of (fun _ (j : Fin (ψ₁.rank - 1)) ↦ if j.1 + 1 < ψ₁.rank - 1 then 0 else
          C (evalLinearHom F K L (dblDualBideriv ψ₁ ψ₂ Δ) c) * X) =
        U * ((dualDrinfeld ψ₁).baseChange (Algebra.algHom F K L)).atT -
          (carlitzTModule F L (Algebra.algHom F K L θ)).toTModule.atT * U := by
  rw [← dblDualInitRow_eval ψ₁ ψ₂ Δ L c,
    show dblDualBideriv ψ₁ ψ₂ Δ = reduceModDualDrinfeld ψ₁ (dblDualInitRow ψ₁ ψ₂ Δ) by
      simp [dblDualBideriv, hr₁, hr₂]]
  exact reduceModDualDrinfeld_spec ψ₁ hr₁ _ (dblDualInitRow_zero_deg ψ₁ ψ₂ Δ hΔ) L c

theorem dblDualBideriv_eq_of_infinite {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (hr₁ : 2 ≤ ψ₁.rank) (hr₂ : 2 ≤ ψ₂.rank)
    (Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F K))
    (hΔ : ∀ i j, diffConstAlgHom F K (Δ i j) = 0) (P : FrobeniusSkewPoly F K)
    (L : Type w) [Field L] [Infinite L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    (h : ∀ c : L, ∃ U : Matrix (Fin 1) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F L),
      -(rowV F ψ₂.rank (c ^ Nat.card F * Algebra.algHom F K L (frobPow F K 1 ψ₂.leadCoeff)) 0 *
          Δ.map (baseChangeAlgHom F K (Algebra.algHom F K L))) -
        Matrix.of (fun _ (j : Fin (ψ₁.rank - 1)) ↦ if j.1 + 1 < ψ₁.rank - 1 then 0 else
          C (evalLinearHom F K L P c) * X) =
        U * ((dualDrinfeld ψ₁).baseChange (Algebra.algHom F K L)).atT -
          (carlitzTModule F L (Algebra.algHom F K L θ)).toTModule.atT * U) :
    P = dblDualBideriv ψ₁ ψ₂ Δ := by
  rw [show dblDualBideriv ψ₁ ψ₂ Δ = reduceModDualDrinfeld ψ₁ (dblDualInitRow ψ₁ ψ₂ Δ) by
    simp [dblDualBideriv, hr₁, hr₂]]
  refine reduceModDualDrinfeld_eq_of_infinite ψ₁ hr₁ _ (dblDualInitRow_zero_deg ψ₁ ψ₂ Δ hΔ) P L
    fun c ↦ ?_
  rw [dblDualInitRow_eval ψ₁ ψ₂ Δ L c]; exact h c

/-- Uniqueness characterization of `dblDualBideriv` by congruence modulo
$\mathrm{Der}_{\mathrm{in}}(\psi_{1, L}^\vee, C_L)$ over all extensions `L : Type v` of `K`. -/
theorem dblDualBideriv_unique_of_inner {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (hr₁ : 2 ≤ ψ₁.rank) (hr₂ : 2 ≤ ψ₂.rank)
    (Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F K))
    (hΔ : ∀ i j, diffConstAlgHom F K (Δ i j) = 0) (P : FrobeniusSkewPoly F K) :
    P = dblDualBideriv ψ₁ ψ₂ Δ ↔
      ∀ (L : Type v) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L] (c : L),
        ∃ U : Matrix (Fin 1) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F L),
          -(rowV F ψ₂.rank (c ^ Nat.card F * Algebra.algHom F K L (frobPow F K 1 ψ₂.leadCoeff)) 0 *
              Δ.map (baseChangeAlgHom F K (Algebra.algHom F K L))) -
            Matrix.of (fun _ (j : Fin (ψ₁.rank - 1)) ↦ if j.1 + 1 < ψ₁.rank - 1 then 0 else
              C (evalLinearHom F K L P c) * X) =
            U * ((dualDrinfeld ψ₁).baseChange (Algebra.algHom F K L)).atT -
              (carlitzTModule F L (Algebra.algHom F K L θ)).toTModule.atT * U := by
  simp only [show dblDualBideriv ψ₁ ψ₂ Δ = reduceModDualDrinfeld ψ₁ (dblDualInitRow ψ₁ ψ₂ Δ) by
    simp [dblDualBideriv, hr₁, hr₂]]
  simpa only [dblDualInitRow_eval] using reduceModDualDrinfeld_congr_iff ψ₁ hr₁
    (dblDualInitRow ψ₁ ψ₂ Δ) (dblDualInitRow_zero_deg ψ₁ ψ₂ Δ hΔ) P

end DoubleDualAlgo

end Papers.arxiv_2606_14399

end
