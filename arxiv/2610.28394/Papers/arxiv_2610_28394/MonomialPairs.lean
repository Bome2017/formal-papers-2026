module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronan Egan, Pádraig Ó Catháin, "On complete
   morphisms of Butson Hadamard matrices", arXiv:2610.28394v1, https://arxiv.org/abs/2610.28394.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Monomial
public import Mathlib.RingTheory.Radical.NatInt
public import Papers.arxiv_2610_28394.Defs
public import Papers.arxiv_2610_28394.ButsonMorphisms
public import Papers.arxiv_2610_28394.Integrality

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-!
# Block-Cyclic Lifts, Prime-Power Morphisms, and Monomial Amiable Pairs

This module constructs the block-cyclic companion lift for $(k, t)$-amiable pairs, proves the
constructive and optimality bounds for prime-power complete morphisms
$\mathrm{BH}(n, q^a) \to \mathrm{BH}(q^{a - b} n, q^b)$ under standard Lean axioms, and establishes
the radical characterization $\mathrm{rad}(k) \mid t$ for $(k, t)$-amiable pairs $(U, Z)$ with
$U$ a generalized permutation matrix, following Ronan Egan and Pádraig Ó Catháin,
*On complete morphisms of Butson Hadamard matrices* (`arXiv:2610.28394v1`).

## Main declarations

- Block-cyclic companion lift: `blockCyclicLiftU`, `blockCyclicLiftU_def`, `blockCyclicLiftZ`,
  `blockCyclicLiftZ_def`, `IsRootMonomial.blockCyclicLiftU`,
  `IsGeneralizedPermutation.blockCyclicLiftU`, `IsAmiablePair.blockCyclicLift`
- Prime-power amiable pairs and optimality bounds: `primePowAmiablePair`,
  `isGeneralizedPermutation_primePowAmiablePair_U`, `primePowCompleteMorphism`,
  `primePowCompleteMorphismOfLe`, `IsAmiablePair.prime_pow_sub_dvd`,
  `CompleteMorphism.prime_pow_sub_dvd`
- Monomial characterization: `IsAmiablePair.isRootMonomial_of_isGeneralizedPermutation`,
  `IsAmiablePair.radical_dvd_of_isGeneralizedPermutation`,
  `exists_isAmiablePair_isGeneralizedPermutation_of_radical_dvd`,
  `exists_isAmiablePair_isGeneralizedPermutation_iff_radical_dvd`,
  `exists_isAmiablePair_mem_monomialGroup_iff_radical_dvd`

## Source correspondence

- `OCathainEganCompleteMorphisms.tex` (`arXiv:2610.28394v1`):
  - Corollary 2.7 (`\label{cor:primepower}`), constructive and optimality bounds (`\cite{OP, OCS}`):
    `blockCyclicLiftU`, `blockCyclicLiftZ`, `IsAmiablePair.blockCyclicLift`, `primePowAmiablePair`,
    `isGeneralizedPermutation_primePowAmiablePair_U`, `primePowCompleteMorphism`,
    `primePowCompleteMorphismOfLe`, `IsAmiablePair.prime_pow_sub_dvd`,
    `CompleteMorphism.prime_pow_sub_dvd`.
  - Proposition 2.8 (`\label{prop:monomial}`): `IsRootMonomial.blockCyclicLiftU`,
    `IsGeneralizedPermutation.blockCyclicLiftU`,
    `IsAmiablePair.isRootMonomial_of_isGeneralizedPermutation`,
    `IsAmiablePair.radical_dvd_of_isGeneralizedPermutation`,
    `exists_isAmiablePair_isGeneralizedPermutation_of_radical_dvd`,
    `exists_isAmiablePair_isGeneralizedPermutation_iff_radical_dvd`,
    `exists_isAmiablePair_mem_monomialGroup_iff_radical_dvd`.
-/

public section

namespace Papers.arxiv_2610_28394

open Matrix
open scoped Kronecker Polynomial

section BlockCyclicLift

private def blockCompanionProd (p : ℕ) {m' : ℕ}
    (U' : Matrix (Fin m') (Fin m') ℂ) : Matrix (Fin p × Fin m') (Fin p × Fin m') ℂ :=
  fun ir js ↦
    if ir.1.val + 1 < p then (if js.1.val = ir.1.val + 1 ∧ ir.2 = js.2 then 1 else 0)
    else if js.1.val = 0 then U' ir.2 js.2 else 0

/-- Block-cyclic companion lift `(p * m') × (p * m')` matrix `U` built from an `m' × m'` matrix
`U'`. -/
noncomputable def blockCyclicLiftU (p : ℕ) {m' : ℕ} (U' : Matrix (Fin m') (Fin m') ℂ) :
    Matrix (Fin (p * m')) (Fin (p * m')) ℂ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (blockCompanionProd p U')

/-- Definitional equation for `blockCyclicLiftU`. -/
lemma blockCyclicLiftU_def (p : ℕ) {m' : ℕ} (U' : Matrix (Fin m') (Fin m') ℂ) :
    blockCyclicLiftU p U' =
      Matrix.reindex finProdFinEquiv finProdFinEquiv
        (fun ir js : Fin p × Fin m' ↦
          if ir.1.val + 1 < p then (if js.1.val = ir.1.val + 1 ∧ ir.2 = js.2 then 1 else 0)
          else if js.1.val = 0 then U' ir.2 js.2 else 0) := (rfl)

/-- Kronecker-Fourier `(p * m') × (p * m')` matrix `Z = F_p ⊗ Z'` for the block-cyclic lift. -/
noncomputable def blockCyclicLiftZ (p : ℕ) {m' : ℕ} (Z' : Matrix (Fin m') (Fin m') ℂ) :
    Matrix (Fin (p * m')) (Fin (p * m')) ℂ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (fourierButson p ⊗ₖ Z')

/-- Definitional equation for `blockCyclicLiftZ`. -/
lemma blockCyclicLiftZ_def (p : ℕ) {m' : ℕ} (Z' : Matrix (Fin m') (Fin m') ℂ) :
    blockCyclicLiftZ p Z' =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (fourierButson p ⊗ₖ Z') := (rfl)

private def cyclicShiftPerm {p m' : ℕ} (hp : 0 < p) (σ' : Equiv.Perm (Fin m')) :
    Equiv.Perm (Fin p × Fin m') where
  toFun js :=
    if _ : js.1.val = 0 then (⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩, σ' js.2)
    else (⟨js.1.val - 1, by have := js.1.isLt; omega⟩, js.2)
  invFun ir :=
    if hlt : ir.1.val + 1 < p then (⟨ir.1.val + 1, hlt⟩, ir.2)
    else (⟨0, hp⟩, σ'.symm ir.2)
  left_inv js := by
    rcases js with ⟨j, s⟩
    by_cases h0 : j.val = 0
    · have hj : j = ⟨0, hp⟩ := Fin.ext h0
      subst hj
      have hnlt : ¬ ((p - 1) + 1 < p) := by omega
      simp [hnlt]
    · have hlt : (j.val - 1) + 1 < p := by have := j.isLt; omega
      simp only [h0, ↓reduceDIte, hlt]
      ext <;> simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
  right_inv ir := by
    rcases ir with ⟨i, r⟩
    by_cases hlt : i.val + 1 < p
    · simp [hlt]
    · have hi : i.val = p - 1 := by have := i.isLt; omega
      simp only [hlt, ↓reduceDIte]
      ext <;> simp [hi]

private lemma blockCompanionProd_entry_eq_ite {p m' : ℕ} (hp : 0 < p)
    {U' : Matrix (Fin m') (Fin m') ℂ} {σ' : Equiv.Perm (Fin m')} {w' : Fin m' → ℂ}
    (hU' : ∀ r s, U' r s = if σ' s = r then w' r else 0) (ir js : Fin p × Fin m') :
    blockCompanionProd p U' ir js =
      if cyclicShiftPerm hp σ' js = ir then
        if ir.1.val + 1 < p then 1 else w' ir.2
      else 0 := by
  rcases ir with ⟨i, r⟩; rcases js with ⟨j, s⟩
  dsimp only [blockCompanionProd, cyclicShiftPerm, Equiv.coe_fn_mk]
  by_cases hlt : i.val + 1 < p
  · simp only [hlt, ↓reduceIte]
    by_cases h0 : j.val = 0
    · have hne1 : p - 1 ≠ i.val := by omega
      simp [h0, Fin.ext_iff, hne1]
    · have hiff : ((⟨j.val - 1, by have := j.isLt; omega⟩ : Fin p), s) = (i, r) ↔
          (j.val = i.val + 1 ∧ r = s) := by
        rw [Prod.mk.injEq, Fin.ext_iff]
        dsimp only
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, h2.symm⟩⟩
      simp only [h0, ↓reduceDIte, hiff]
  · have hi : i.val = p - 1 := by have := i.isLt; omega
    simp only [hlt, ↓reduceIte]
    by_cases h0 : j.val = 0
    · have hiff : ((⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ : Fin p), σ' s) = (i, r) ↔
          σ' s = r := by
        rw [Prod.mk.injEq, Fin.ext_iff]; simp [hi]
      simp only [h0, ↓reduceDIte, ↓reduceIte, hU' r s, hiff]
    · have hne : j.val - 1 ≠ p - 1 := by have := j.isLt; omega
      simp [h0, Fin.ext_iff, hi, hne]

private lemma blockCyclicLiftU_monomial_data {p m' : ℕ} (hp : 0 < p)
    {U' : Matrix (Fin m') (Fin m') ℂ} {σ' : Equiv.Perm (Fin m')} {w' : Fin m' → ℂ}
    (hU' : ∀ r s, U' r s = if σ' s = r then w' r else 0) :
    ∃ (σ : Equiv.Perm (Fin (p * m'))) (w : Fin (p * m') → ℂ),
      (∀ u, w u = 1 ∨ ∃ r, w u = w' r) ∧
        ∀ u v, blockCyclicLiftU p U' u v = if σ v = u then w u else 0 := by
  let e : Fin p × Fin m' ≃ Fin (p * m') := finProdFinEquiv
  let σ : Equiv.Perm (Fin (p * m')) := e.symm.trans ((cyclicShiftPerm hp σ').trans e)
  refine ⟨σ, fun u ↦ if (e.symm u).1.val + 1 < p then 1 else w' (e.symm u).2,
    fun u ↦ by dsimp only; split_ifs <;> [exact Or.inl rfl; exact Or.inr ⟨_, rfl⟩],
    fun u v ↦ ?_⟩
  change blockCompanionProd p U' (e.symm u) (e.symm v) = _
  rw [blockCompanionProd_entry_eq_ite hp hU']
  have hiff : cyclicShiftPerm hp σ' (e.symm v) = e.symm u ↔ σ v = u := by
    change _ ↔ e (cyclicShiftPerm hp σ' (e.symm v)) = u
    exact ⟨fun h ↦ by rw [h, e.apply_symm_apply], fun h ↦ by simpa using congrArg e.symm h⟩
  simp only [hiff]

/-- `blockCyclicLiftU` preserves `IsRootMonomial t` for $p > 0$. -/
theorem IsRootMonomial.blockCyclicLiftU {p m' t : ℕ} (hp : 0 < p)
    {U' : Matrix (Fin m') (Fin m') ℂ} (hU' : IsRootMonomial t U') :
    IsRootMonomial t (blockCyclicLiftU p U') := by
  obtain ⟨σ', w', hw', hU'⟩ := isRootMonomial_iff.mp hU'
  obtain ⟨σ, w, hw, h⟩ := blockCyclicLiftU_monomial_data hp hU'
  exact isRootMonomial_iff.mpr ⟨σ, w,
    fun u ↦ (hw u).elim (fun h1 ↦ by simp [h1]) fun ⟨_, hr⟩ ↦ hr ▸ hw' _, h⟩

/-- `blockCyclicLiftU` preserves `IsGeneralizedPermutation` for $p > 0$. -/
theorem IsGeneralizedPermutation.blockCyclicLiftU {p m' : ℕ} (hp : 0 < p)
    {U' : Matrix (Fin m') (Fin m') ℂ} (hU' : U'.IsGeneralizedPermutation) :
    (blockCyclicLiftU p U').IsGeneralizedPermutation := by
  obtain ⟨σ', w', hw', hU'⟩ := isGeneralizedPermutation_iff.mp hU'
  obtain ⟨σ, w, hw, h⟩ := blockCyclicLiftU_monomial_data hp hU'
  exact isGeneralizedPermutation_iff.mpr ⟨σ, w,
    fun u ↦ (hw u).elim (fun h1 ↦ by simp [h1]) fun ⟨_, hr⟩ ↦ hr ▸ hw' _, h⟩

private lemma blockCompanionProd_pow_le {p m' : ℕ} (hp : 0 < p)
    (U' : Matrix (Fin m') (Fin m') ℂ) {c : ℕ} (hc : c ≤ p) (ir js : Fin p × Fin m') :
    (blockCompanionProd p U' ^ c) ir js =
      if ir.1.val + c < p then
        if js.1.val = ir.1.val + c ∧ ir.2 = js.2 then 1 else 0
      else
        if js.1.val = ir.1.val + c - p then U' ir.2 js.2 else 0 := by
  induction c generalizing ir js with
  | zero =>
    rcases ir with ⟨i, r⟩; rcases js with ⟨j, s⟩
    simp only [add_zero, i.isLt, ↓reduceIte, pow_zero, Matrix.one_apply, Prod.mk.injEq,
      Fin.ext_iff]
    by_cases hij : j.val = i.val <;> by_cases hrs : r = s <;> simp [hij, hrs, Ne.symm]
  | succ c ih =>
    have hc_lt : c < p := Nat.lt_of_succ_le hc
    rw [pow_succ', Matrix.mul_apply]
    rcases ir with ⟨i, r⟩; rcases js with ⟨j, s⟩
    by_cases hlt1 : i.val + 1 < p
    · let next : Fin p × Fin m' := (⟨i.val + 1, hlt1⟩, r)
      rw [Fintype.sum_eq_single next fun l hl ↦ by
        have hcond : ¬ (l.1.val = i.val + 1 ∧ r = l.2) := fun ⟨h1, h2⟩ ↦
          hl (Prod.ext (Fin.ext h1) h2.symm)
        simp [blockCompanionProd, hlt1, hcond]]
      rw [show blockCompanionProd p U' (i, r) next = 1 by simp [blockCompanionProd, hlt1, next],
        one_mul, ih hc_lt.le next (j, s)]
      dsimp only [next]; simp only [show (i.val + 1) + c = i.val + (c + 1) by omega]
    · rw [Fintype.sum_prod_type, Fintype.sum_eq_single ⟨0, hp⟩ fun a ha ↦
        Finset.sum_eq_zero fun b _ ↦ by
          have ha0 : a.val ≠ 0 := fun h0 ↦ ha (Fin.ext h0)
          simp [blockCompanionProd, hlt1, ha0]]
      have hterm (b : Fin m') :
          blockCompanionProd p U' (i, r) (⟨0, hp⟩, b) *
            (blockCompanionProd p U' ^ c) (⟨0, hp⟩, b) (j, s) =
          U' r b * (if j.val = c ∧ b = s then 1 else 0) := by
        rw [show blockCompanionProd p U' (i, r) (⟨0, hp⟩, b) = U' r b by
          simp [blockCompanionProd, hlt1], ih hc_lt.le (⟨0, hp⟩, b) (j, s)]
        dsimp only; rw [zero_add, ite_eq_left_iff.mpr fun h ↦ (h hc_lt).elim]
      rw [Finset.sum_congr rfl fun b _ ↦ hterm b]
      simp only [show ¬ (i.val + (c + 1) < p) by have := i.isLt; omega, ↓reduceIte,
        show i.val + (c + 1) - p = c by have := i.isLt; omega]
      by_cases hjc : j.val = c
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hjc).elim),
          Fintype.sum_eq_single s (fun b hb ↦ by simp [hjc, hb])]
        simp [hjc]
      · simp [hjc]

private lemma blockCompanionProd_pow_p {p m' : ℕ} (hp : 0 < p)
    (U' : Matrix (Fin m') (Fin m') ℂ) :
    blockCompanionProd p U' ^ p = (1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ U' := by
  ext ir js
  rw [blockCompanionProd_pow_le hp U' le_rfl ir js, Matrix.kroneckerMap_apply]
  simp only [show ¬ (ir.1.val + p < p) by omega, ↓reduceIte,
    show ir.1.val + p - p = ir.1.val by omega, Matrix.one_apply]
  have hiff : js.1.val = ir.1.val ↔ ir.1 = js.1 := ⟨fun h ↦ Fin.ext h.symm, fun h ↦ by rw [h]⟩
  by_cases h : ir.1 = js.1 <;> simp [h, hiff]

private def oneKroneckerAlgHom (p m' : ℕ) :
    Matrix (Fin m') (Fin m') ℂ →ₐ[ℂ] Matrix (Fin p × Fin m') (Fin p × Fin m') ℂ where
  toFun M := (1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ M
  map_one' := Matrix.one_kronecker_one
  map_mul' A B := by rw [← Matrix.mul_kronecker_mul, one_mul]
  map_zero' := Matrix.kronecker_zero _
  map_add' A B := Matrix.kronecker_add _ A B
  commutes' c := by
    change (1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ (algebraMap ℂ (Matrix (Fin m') (Fin m') ℂ) c) =
      algebraMap ℂ (Matrix (Fin p × Fin m') (Fin p × Fin m') ℂ) c
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Matrix.kronecker_smul, Matrix.one_kronecker_one]

private lemma blockCompanionProd_mem_unitaryGroup {p m' : ℕ} (hp : 0 < p)
    {U' : Matrix (Fin m') (Fin m') ℂ} (hU' : U' ∈ Matrix.unitaryGroup (Fin m') ℂ) :
    blockCompanionProd p U' ∈ Matrix.unitaryGroup (Fin p × Fin m') ℂ := by
  set U₀ := blockCompanionProd p U'
  let nxt : Fin p → Fin p := fun i ↦ ⟨(i.val + 1) % p, Nat.mod_lt _ hp⟩
  have hnxt_val (i : Fin p) : (nxt i).val = if i.val + 1 < p then i.val + 1 else 0 := by
    dsimp only [nxt]
    split_ifs with hlt <;> [exact Nat.mod_eq_of_lt hlt;
      rw [show i.val + 1 = p by have := i.isLt; omega, Nat.mod_self]]
  have hnxt_inj : Function.Injective nxt := fun i₁ i₂ h ↦ by
    have hv := (hnxt_val i₁).symm.trans ((congrArg Fin.val h).trans (hnxt_val i₂))
    exact Fin.ext (by split_ifs at hv <;> have := i₁.isLt <;> have := i₂.isLt <;> omega)
  have hzero (i a : Fin p) (ha : a ≠ nxt i) (r b : Fin m') : U₀ (i, r) (a, b) = 0 := by
    have hne : a.val ≠ (nxt i).val := fun h0 ↦ ha (Fin.ext h0)
    rw [hnxt_val] at hne
    by_cases hi : i.val + 1 < p <;> simp [U₀, blockCompanionProd, hi] at hne ⊢ <;> simp [hne]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hU'_unit : U' * U'ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU'
  ext ⟨i₁, r₁⟩ ⟨i₂, r₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hi : i₁ = i₂
  · subst hi
    rw [Fintype.sum_eq_single (nxt i₁) (fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ by
      rw [hzero i₁ a ha r₁ b, zero_mul])]
    by_cases h₁ : i₁.val + 1 < p
    · have hnv : (nxt i₁).val = i₁.val + 1 := by simp [hnxt_val, h₁]
      rw [Fintype.sum_eq_single r₁ fun b hb ↦ by
        simp [U₀, blockCompanionProd, h₁, hnv, hb.symm]]
      by_cases hr : r₁ = r₂
      · subst hr; simp [U₀, blockCompanionProd, h₁, hnv]
      · simp [U₀, blockCompanionProd, h₁, hnv, hr, Ne.symm hr]
    · have hnv : (nxt i₁).val = 0 := by simp [hnxt_val, h₁]
      have hsum : (∑ b : Fin m', U₀ (i₁, r₁) (nxt i₁, b) * U₀ᴴ (nxt i₁, b) (i₁, r₂)) =
          (U' * U'ᴴ) r₁ r₂ := by
        rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun b _ ↦ by
          simp [U₀, blockCompanionProd, Matrix.conjTranspose_apply, h₁, hnv]
      rw [hsum, hU'_unit, Matrix.one_apply, Matrix.one_apply]
      by_cases hr : r₁ = r₂ <;> simp [hr]
  · rw [Matrix.one_apply_ne fun h ↦ hi (congrArg Prod.fst h)]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases ha : a = nxt i₁
    · simp [Matrix.conjTranspose_apply, hzero i₂ a (fun h2 ↦ hi (hnxt_inj (ha.symm.trans h2))) r₂ b]
    · rw [hzero i₁ a ha r₁ b, zero_mul]

private lemma blockCompanionProd_pow_mul_entry_pow_eq_one {p k' t m' : ℕ}
    {U' Z' : Matrix (Fin m') (Fin m') ℂ} (h : IsFlatPair k' t U' Z') (hp : 0 < p) (hk' : 0 < k')
    (hpt : p ∣ t) (j : ℕ) (ir js : Fin p × Fin m') :
    ((blockCompanionProd p U' ^ j * (fourierButson p ⊗ₖ Z')) ir js) ^ t = 1 := by
  rcases ir with ⟨i, r⟩; rcases js with ⟨l, s⟩
  set U₀ := blockCompanionProd p U'
  set Z₀ := fourierButson p ⊗ₖ Z'
  set q := j / p
  set c := j % p
  have hc_lt : c < p := Nat.mod_lt j hp
  have hj_eq : U₀ ^ j = ((1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ (U' ^ q)) * (U₀ ^ c) := by
    conv_lhs => rw [← Nat.div_add_mod j p]
    rw [pow_add, pow_mul, blockCompanionProd_pow_p hp U']
    exact congrArg (· * U₀ ^ c) ((oneKroneckerAlgHom p m').map_pow U' q).symm
  have hprod_apply (i' j' : Fin p) (r' s' : Fin m') :
      (((1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ (U' ^ q)) * (U₀ ^ c)) (i', r') (j', s') =
        if j'.val = (i'.val + c) % p then
          (U' ^ (if i'.val + c < p then q else q + 1)) r' s'
        else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type,
      Fintype.sum_eq_single i' (fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ by
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm ha)])]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
    by_cases hltc : i'.val + c < p
    · have hb_eq (b : Fin m') : (U₀ ^ c) (i', b) (j', s') =
          if j'.val = i'.val + c ∧ b = s' then 1 else 0 := by
        rw [blockCompanionProd_pow_le hp U' hc_lt.le (i', b) (j', s')]
        dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ (h hltc).elim]
      simp only [hb_eq, hltc, ↓reduceIte, Nat.mod_eq_of_lt hltc]
      by_cases hjc : j'.val = i'.val + c
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hjc).elim),
          Fintype.sum_eq_single s' fun b hb ↦ by simp [hjc, hb]]
        simp [hjc]
      · simp [hjc]
    · have hmod : (i'.val + c) % p = i'.val + c - p := by
        rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hltc),
          Nat.mod_eq_of_lt (by have := i'.isLt; omega)]
      have hb_eq (b : Fin m') : (U₀ ^ c) (i', b) (j', s') =
          if j'.val = i'.val + c - p then U' b s' else 0 := by
        rw [blockCompanionProd_pow_le hp U' hc_lt.le (i', b) (j', s')]
        dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ (hltc h).elim]
      simp only [hb_eq, hltc, ↓reduceIte, hmod]
      by_cases hjc : j'.val = i'.val + c - p
      · simp only [hjc, ↓reduceIte, ← Matrix.mul_apply, ← pow_succ]
      · simp [hjc]
  rw [hj_eq, Matrix.mul_apply, Fintype.sum_prod_type]
  let a₀ : Fin p := ⟨(i.val + c) % p, Nat.mod_lt _ hp⟩
  let q' : ℕ := if i.val + c < p then q else q + 1
  rw [Fintype.sum_eq_single a₀ fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ by
    have ha' : a.val ≠ (i.val + c) % p := fun h0 ↦ ha (Fin.ext h0)
    rw [hprod_apply i a r b, ite_eq_right_iff.mpr (fun h0 ↦ (ha' h0).elim), zero_mul]]
  have hrew : (∑ b : Fin m',
      (((1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ (U' ^ q)) * (U₀ ^ c)) (i, r) (a₀, b) *
        Z₀ (a₀, b) (l, s)) = fourierButson p a₀ l * (U' ^ q' * Z') r s := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by
      rw [hprod_apply i a₀ r b, ite_eq_left_iff.mpr fun h0 ↦ (h0 rfl).elim]
      simp [q', Z₀, Matrix.kroneckerMap_apply, mul_left_comm]
  rw [hrew, mul_pow, (isButsonHadamard_fourierButson_of_dvd hp hpt).entry_pow_eq_one a₀ l,
    h.pow_mul_entry_pow_eq_one_all hk' q' r s, mul_one]

/-- Block-cyclic lift of a $(k', t)$-amiable pair $(U', Z')$ of size $m'$ to a $(p k', t)$-amiable
pair of size $p m'$ whenever $p$ is a prime dividing both $k'$ and $t$. -/
theorem IsAmiablePair.blockCyclicLift {p k' t m' : ℕ} {U' Z' : Matrix (Fin m') (Fin m') ℂ}
    (h : IsAmiablePair k' t U' Z') (hp : p.Prime) (hk' : 0 < k') (ht : 0 < t)
    (hpk' : p ∣ k') (hpt : p ∣ t) :
    IsAmiablePair (p * k') t (blockCyclicLiftU p U') (blockCyclicLiftZ p Z') := by
  set U₀ := blockCompanionProd p U'
  set Z₀ := fourierButson p ⊗ₖ Z'
  have hZ₀_BH : IsButsonHadamard t Z₀ :=
    (isButsonHadamard_fourierButson_of_dvd hp.pos hpt).kronecker
      (h.isButsonHadamard_Z hk' ht) (Nat.lcm_self t).dvd
  have hU₀_unit : U₀ ∈ Matrix.unitaryGroup (Fin p × Fin m') ℂ :=
    blockCompanionProd_mem_unitaryGroup hp.pos h.isFlatPair.mem_unitaryGroup
  have hU₀_cyc : Polynomial.aeval U₀ (Polynomial.cyclotomic (p * k') ℂ) = 0 := by
    rw [mul_comm p k', ← Polynomial.cyclotomic_expand_eq_cyclotomic hp hpk' ℂ,
      Polynomial.expand_aeval, blockCompanionProd_pow_p hp.pos U']
    change Polynomial.aeval (oneKroneckerAlgHom p m' U') (Polynomial.cyclotomic k' ℂ) = 0
    rw [Polynomial.aeval_algHom_apply, h.isFlatPair.aeval_cyclotomic, map_zero]
  let eAlg := Matrix.reindexAlgEquiv ℂ ℂ (finProdFinEquiv : Fin p × Fin m' ≃ Fin (p * m'))
  refine isAmiablePair_iff.mpr ⟨isFlatPair_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · have hU₀_mul : U₀ * U₀ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU₀_unit
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, blockCyclicLiftU_def]
    change (Matrix.reindex finProdFinEquiv finProdFinEquiv U₀) *
      (Matrix.reindex finProdFinEquiv finProdFinEquiv U₀)ᴴ = 1
    rw [Matrix.conjTranspose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv, hU₀_mul, Matrix.submatrix_one_equiv]
  · change Polynomial.aeval (eAlg U₀) (Polynomial.cyclotomic (p * k') ℂ) = 0
    rw [Polynomial.aeval_algHom_apply, hU₀_cyc, map_zero]
  · intro j _ u v
    have hpow : (blockCyclicLiftU p U') ^ j * blockCyclicLiftZ p Z' =
        Matrix.reindex finProdFinEquiv finProdFinEquiv (U₀ ^ j * Z₀) := by
      change (eAlg U₀) ^ j * eAlg Z₀ = eAlg (U₀ ^ j * Z₀); rw [← map_pow, ← map_mul]
    rw [hpow, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact blockCompanionProd_pow_mul_entry_pow_eq_one h.isFlatPair hp.pos hk' hpt j _ _
  · have hmul := (hZ₀_BH.reindex finProdFinEquiv finProdFinEquiv).isHadamard.mul_conjTranspose
    rwa [Fintype.card_fin] at hmul

end BlockCyclicLift

section PrimePowerMorphisms

private noncomputable def baseAmiablePairOfDvd {k t : ℕ} (hk : 0 < k) (hdvd : k ∣ t) :
    AmiablePair 1 k t where
  U := (((zetaRoot k hk : ℂˣ) : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  Z := 1
  mem_unitaryGroup := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, smul_mul_smul_comm, mul_one,
      mul_star_coe_rootOfUnity hk (zetaRoot k hk), one_smul]
  aeval_cyclotomic := by
    let z : ℂ := (((zetaRoot k hk : ℂˣ) : ℂ))
    have hz : algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ) z =
        z • (1 : Matrix (Fin 1) (Fin 1) ℂ) := Algebra.algebraMap_eq_smul_one z
    have hroot : Polynomial.aeval z (Polynomial.cyclotomic k ℂ) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
      exact (isPrimitiveRoot_zetaRoot k hk).isRoot_cyclotomic hk
    rw [← hz, Polynomial.aeval_algebraMap_apply, hroot, map_zero]
  pow_mul_entry_pow_eq_one j _ r s := by
    obtain ⟨d, rfl⟩ := hdvd
    rw [smul_pow, one_pow, mul_one, Subsingleton.elim r 0, Subsingleton.elim s 0]
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    have hexp : j * (k * d) = k * (j * d) := by ring
    rw [← pow_mul, hexp, pow_mul, (isPrimitiveRoot_zetaRoot k hk).pow_eq_one, one_pow]
  mul_conjTranspose_Z := by simp

private lemma isRootMonomial_baseAmiablePairOfDvd {k t : ℕ} (hk : 0 < k) (hdvd : k ∣ t) :
    IsRootMonomial t (baseAmiablePairOfDvd hk hdvd).U := by
  obtain ⟨d, rfl⟩ := hdvd
  refine isRootMonomial_iff.mpr ⟨1, fun _ ↦ (((zetaRoot k hk : ℂˣ) : ℂ)),
    fun _ ↦ by rw [pow_mul, (isPrimitiveRoot_zetaRoot k hk).pow_eq_one, one_pow], fun i j ↦ ?_⟩
  fin_cases i; fin_cases j; simp [baseAmiablePairOfDvd]

private def AmiablePair.congrK {m k₁ k₂ t : ℕ} (hk : k₁ = k₂) (P : AmiablePair m k₁ t) :
    AmiablePair m k₂ t := hk ▸ P

private lemma AmiablePair.congrK_U {m k₁ k₂ t : ℕ} (hk : k₁ = k₂) (P : AmiablePair m k₁ t) :
    (P.congrK hk).U = P.U := by subst hk; rfl

private lemma isAmiablePair_finCongr {k t m₁ m₂ : ℕ} (hm : m₁ = m₂)
    {U Z : Matrix (Fin m₁) (Fin m₁) ℂ} (h : IsAmiablePair k t U Z) :
    IsAmiablePair k t (Matrix.reindex (finCongr hm) (finCongr hm) U)
      (Matrix.reindex (finCongr hm) (finCongr hm) Z) := by subst hm; simpa using h

private noncomputable def primePowAmiablePairAux {q : ℕ} (hq : q.Prime) {b : ℕ} (hb : 0 < b) :
    ∀ n : ℕ, { P : AmiablePair (q ^ n) (q ^ (b + n)) (q ^ b) // IsRootMonomial (q ^ b) P.U }
  | 0 =>
    let hk0 : q ^ b = q ^ (b + 0) := congrArg (q ^ ·) (Nat.add_zero b).symm
    ⟨(baseAmiablePairOfDvd (pow_pos hq.pos b) dvd_rfl).congrK hk0,
      isRootMonomial_baseAmiablePairOfDvd (pow_pos hq.pos b) dvd_rfl⟩
  | n + 1 =>
    let ⟨P, hP_mono⟩ := primePowAmiablePairAux hq hb n
    let hm_eq : q * q ^ n = q ^ (n + 1) := (pow_succ' q n).symm
    let hk_eq : q * q ^ (b + n) = q ^ (b + (n + 1)) := by rw [← pow_succ', Nat.add_assoc]
    let hlift := P.isAmiablePair.blockCyclicLift hq (pow_pos hq.pos (b + n)) (pow_pos hq.pos b)
      (dvd_pow_self q (Nat.add_pos_left hb n).ne') (dvd_pow_self q hb.ne')
    let P_next :=
      (AmiablePair.ofIsAmiablePair _ _ (isAmiablePair_finCongr hm_eq hlift)).congrK hk_eq
    have hP_next_mono : IsRootMonomial (q ^ b) P_next.U := by
      rw [AmiablePair.congrK_U, AmiablePair.ofIsAmiablePair_U]
      exact (hP_mono.blockCyclicLiftU hq.pos).reindex (finCongr hm_eq)
    ⟨P_next, hP_next_mono⟩

/-- Explicit prime-power $(q^a, q^b)$-amiable pair of optimal size $m = q^{a - b}$ for prime $q$
and $0 < b \le a$. -/
noncomputable def primePowAmiablePair {q : ℕ} (hq : q.Prime) {a b : ℕ} (hb : 0 < b)
    (hba : b ≤ a) : AmiablePair (q ^ (a - b)) (q ^ a) (q ^ b) :=
  (primePowAmiablePairAux hq hb (a - b)).1.congrK (congrArg (q ^ ·) (Nat.add_sub_of_le hba))

/-- The matrix $U$ of `primePowAmiablePair hq hb hba` is a generalized permutation matrix. -/
theorem isGeneralizedPermutation_primePowAmiablePair_U {q : ℕ} (hq : q.Prime) {a b : ℕ}
    (hb : 0 < b) (hba : b ≤ a) : (primePowAmiablePair hq hb hba).U.IsGeneralizedPermutation := by
  rw [primePowAmiablePair, AmiablePair.congrK_U]
  exact (primePowAmiablePairAux hq hb (a - b)).2.isGeneralizedPermutation (pow_pos hq.pos b)

/-- Explicit complete morphism $\mathrm{BH}(n, q^a) \to \mathrm{BH}(q^{a - b} n, q^b)$ for prime
$q$ and $0 < b \le a$. -/
noncomputable def primePowCompleteMorphism {q : ℕ} (hq : q.Prime) {a b : ℕ} (hb : 0 < b)
    (hba : b ≤ a) : CompleteMorphism (q ^ a) (q ^ (a - b)) (q ^ b) :=
  (completeMorphismEquivAmiablePair (pow_pos hq.pos a) (pow_pos hq.pos (a - b))
    (pow_pos hq.pos b)).symm (primePowAmiablePair hq hb hba)

/-- Inclusion complete morphism $\mathrm{BH}(n, q^a) \to \mathrm{BH}(n, q^b)$ of block size $m = 1$
when $a \le b$. -/
noncomputable def primePowCompleteMorphismOfLe {q : ℕ} {a b : ℕ}
    (hab : a ≤ b) : CompleteMorphism (q ^ a) 1 (q ^ b) :=
  CompleteMorphism.ofDvd (pow_dvd_pow q hab)

private lemma totient_lcm_prime_pow_div {q a b : ℕ} (hq : q.Prime) (hb : 0 < b) (hba : b ≤ a) :
    (Nat.lcm (q ^ a) (q ^ b)).totient / (q ^ b).totient = q ^ (a - b) := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  have hexp : a - 1 = (a - b) + (b - 1) := by omega
  rw [Nat.lcm_eq_left (pow_dvd_pow q hba), Nat.totient_prime_pow hq ha,
    Nat.totient_prime_pow hq hb, hexp, pow_add, mul_assoc, ← Nat.totient_prime_pow hq hb]
  exact Nat.mul_div_cancel _ (Nat.totient_pos.mpr (pow_pos hq.pos b))

/-- Optimality of the prime-power block size: for prime $q$, $0 < b \le a$, and any
$(q^a, q^b)$-amiable pair of size $m$, $q^{a - b}$ divides $m$. -/
theorem IsAmiablePair.prime_pow_sub_dvd {q a b m : ℕ} {U Z : Matrix (Fin m) (Fin m) ℂ}
    (h : IsAmiablePair (q ^ a) (q ^ b) U Z) (hq : q.Prime) (hb : 0 < b) (hba : b ≤ a) :
    q ^ (a - b) ∣ m := by
  rw [← totient_lcm_prime_pow_div hq hb hba]
  exact h.totient_lcm_div_totient_dvd (pow_pos hq.pos a) (pow_pos hq.pos b)

/-- Optimality of the prime-power block size for complete morphisms: for prime $q$, $0 < b \le a$,
and any complete morphism $\mathrm{BH}(n, q^a) \to \mathrm{BH}(m n, q^b)$, $q^{a - b}$ divides
$m$. -/
theorem CompleteMorphism.prime_pow_sub_dvd {q a b m : ℕ}
    (φ : CompleteMorphism (q ^ a) m (q ^ b)) (hq : q.Prime) (hb : 0 < b) (hba : b ≤ a) :
    q ^ (a - b) ∣ m := by
  rw [← totient_lcm_prime_pow_div hq hb hba]
  exact φ.totient_lcm_div_totient_dvd (pow_pos hq.pos a) (pow_pos hq.pos b)

end PrimePowerMorphisms

section MonomialCharacterization

/-- If $(U, Z)$ is a $(k, t)$-amiable pair on `Fin m` ($k > 0$, $m > 0$) and $U$ is a generalized
permutation matrix, then all phases of $U$ are $t$-th roots of unity (`IsRootMonomial t U`). -/
theorem IsAmiablePair.isRootMonomial_of_isGeneralizedPermutation {k t m : ℕ}
    {U Z : Matrix (Fin m) (Fin m) ℂ} (h : IsAmiablePair k t U Z) (hk : 0 < k) (hm : 0 < m)
    (hU : U.IsGeneralizedPermutation) : IsRootMonomial t U := by
  obtain ⟨σ, w, _, hU_eq⟩ := isGeneralizedPermutation_iff.mp hU
  let s₀ : Fin m := ⟨0, hm⟩
  refine isRootMonomial_iff.mpr ⟨σ, w, fun i ↦ ?_, hU_eq⟩
  have hsingle : ∀ l : Fin m, l ≠ σ⁻¹ i → U i l * Z l s₀ = 0 := fun l hl ↦ by
    have hne : σ l ≠ i := fun h1 ↦ hl (by rw [← h1]; exact (σ.symm_apply_apply l).symm)
    simp [hU_eq i l, hne]
  have happ : σ (σ⁻¹ i) = i := by rw [Equiv.Perm.inv_def, σ.apply_symm_apply]
  have hUZ_eq : (U * Z) i s₀ = w i * Z (σ⁻¹ i) s₀ := by
    rw [Matrix.mul_apply, Fintype.sum_eq_single (σ⁻¹ i) hsingle, hU_eq i (σ⁻¹ i),
      ite_eq_left_iff.mpr fun hne ↦ (hne happ).elim]
  have hUZ_pow : ((U * Z) i s₀) ^ t = 1 := by
    simpa using h.isFlatPair.pow_mul_entry_pow_eq_one_all hk 1 i s₀
  have hZ_pow : (Z (σ⁻¹ i) s₀) ^ t = 1 := by
    simpa using h.isFlatPair.pow_mul_entry_pow_eq_one_all hk 0 (σ⁻¹ i) s₀
  rw [hUZ_eq, mul_pow, hZ_pow, mul_one] at hUZ_pow
  exact hUZ_pow

private lemma aeval_mulVec_of_mulVec_eq_smul {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    {v : Fin m → ℂ} {μ : ℂ} (hv : A *ᵥ v = μ • v) (Q : ℂ[X]) :
    (Polynomial.aeval A Q) *ᵥ v = (Polynomial.aeval μ Q) • v := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Matrix.add_mulVec, hp, hq, map_add, add_smul]
  | monomial n c =>
    have hpow : ∀ r : ℕ, (A ^ r) *ᵥ v = (μ ^ r) • v := fun r ↦ by
      induction r with
      | zero => simp
      | succ r ihr =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ihr, Matrix.mulVec_smul, hv, smul_smul, pow_succ]
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      show algebraMap ℂ ℂ c = c from rfl, smul_mul_assoc, one_mul, Matrix.smul_mulVec, hpow n,
      smul_smul]

private lemma isPrimitiveRoot_eigenvalue_pow_ordProj {k m p : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hk : 0 < k) (hcyc : Polynomial.aeval U (Polynomial.cyclotomic k ℂ) = 0)
    {ω : ℂ} {x : Fin m → ℂ} (hx_ne : x ≠ 0)
    (hx_eig : (U ^ (k / p ^ k.factorization p)) *ᵥ x = ω • x) :
    IsPrimitiveRoot ω (p ^ k.factorization p) := by
  set e := k / p ^ k.factorization p
  set W := U ^ e
  let E : Submodule ℂ (Fin m → ℂ) := LinearMap.ker (Matrix.toLin' W - ω • LinearMap.id)
  have hx_mem : x ∈ E := by simp [E, LinearMap.mem_ker, hx_eig]
  have hE_nontriv : Nontrivial E :=
    ⟨⟨0, E.zero_mem⟩, ⟨x, hx_mem⟩, fun h0 ↦ hx_ne (congrArg Subtype.val h0).symm⟩
  have hWU_comm : W * U = U * W := by dsimp only [W]; rw [← pow_succ, ← pow_succ']
  have hU_inv : ∀ y ∈ E, Matrix.toLin' U y ∈ E := fun y hy ↦ by
    simp only [E, LinearMap.mem_ker, LinearMap.sub_apply, Matrix.toLin'_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero] at hy ⊢
    rw [Matrix.mulVec_mulVec, hWU_comm, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_smul]
  obtain ⟨μ, hμ_eig⟩ := Module.End.exists_eigenvalue ((Matrix.toLin' U).restrict hU_inv)
  obtain ⟨u, hu_mem, hu_ne⟩ := hμ_eig.exists_hasEigenvector
  let y : Fin m → ℂ := u.1
  have hy_ne : y ≠ 0 := fun h0 ↦ hu_ne (Subtype.ext h0)
  have hU_y : U *ᵥ y = μ • y := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hu_mem)
  have hW_y_ω : W *ᵥ y = ω • y := by
    have hu := u.2
    simp only [E, LinearMap.mem_ker, LinearMap.sub_apply, Matrix.toLin'_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero] at hu
    exact hu
  have hW_y_μ : W *ᵥ y = (μ ^ e) • y := by
    simpa [W] using aeval_mulVec_of_mulVec_eq_smul hU_y (Polynomial.X ^ e)
  have hω_eq : ω = μ ^ e := sub_eq_zero.mp
    ((smul_eq_zero.mp (by rw [sub_smul, ← hW_y_ω, ← hW_y_μ, sub_self])).resolve_right hy_ne)
  have hcyc_y := aeval_mulVec_of_mulVec_eq_smul hU_y (Polynomial.cyclotomic k ℂ)
  rw [hcyc, Matrix.zero_mulVec] at hcyc_y
  let _ : NeZero k := ⟨hk.ne'⟩
  have hμ_prim : IsPrimitiveRoot μ k := (Polynomial.isRoot_cyclotomic_iff (R := ℂ)).mp
    (by simpa [Polynomial.IsRoot.def] using (smul_eq_zero.mp hcyc_y.symm).resolve_right hy_ne)
  rw [hω_eq]
  exact hμ_prim.pow hk (Nat.div_mul_cancel (Nat.ordProj_dvd k p)).symm

private lemma cycle_eigenvector_of_isRootMonomial {t m : ℕ} (ht : 0 < t) (hm : 0 < m)
    {W : Matrix (Fin m) (Fin m) ℂ} (hW : IsRootMonomial t W) :
    ∃ (c : ℕ) (δ : ℂ), 0 < c ∧ δ ^ t = 1 ∧
      ∀ ω : ℂ, ω ^ c = δ → ∃ x : Fin m → ℂ, x ≠ 0 ∧ W *ᵥ x = ω • x := by
  classical
  obtain ⟨τ, v, hv, hW_eq⟩ := isRootMonomial_iff.mp hW
  let σ : Equiv.Perm (Fin m) := τ⁻¹
  have hW_mulVec : ∀ (x : Fin m → ℂ) (j : Fin m), (W *ᵥ x) j = v j * x (σ j) := fun x j ↦ by
    have hsingle : ∀ l : Fin m, l ≠ σ j → W j l * x l = 0 := fun l hl ↦ by
      have hne : τ l ≠ j := fun h1 ↦ hl (by rw [← h1]; exact (τ.symm_apply_apply l).symm)
      simp [hW_eq j l, hne]
    have happ : τ (σ j) = j := by
      change τ (τ⁻¹ j) = j; rw [Equiv.Perm.inv_def, τ.apply_symm_apply]
    rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single (σ j) hsingle, hW_eq j (σ j),
      ite_eq_left_iff.mpr fun hne ↦ (hne happ).elim]
  let i₀ : Fin m := ⟨0, hm⟩
  have hexists_per : ∃ r > 0, (σ^[r]) i₀ = i₀ := ⟨orderOf σ, orderOf_pos σ, by
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]⟩
  let c := Nat.find hexists_per
  have hc_pos : 0 < c := (Nat.find_spec hexists_per).1
  have hc_eq : (σ^[c]) i₀ = i₀ := (Nat.find_spec hexists_per).2
  have hinj : ∀ {a b : ℕ}, a < c → b < c → (σ^[a]) i₀ = (σ^[b]) i₀ → a = b := by
    have hlt : ∀ {a b : ℕ}, a < b → b < c → (σ^[a]) i₀ ≠ (σ^[b]) i₀ := fun {a b} hab hbc heq ↦
      Nat.find_min hexists_per (by omega : b - a < c) ⟨Nat.sub_pos_of_lt hab,
        (σ.injective.iterate a) (by rw [← Function.iterate_add_apply, Nat.add_sub_of_le hab.le,
          heq])⟩
    intro a b ha hb heq
    rcases lt_trichotomy a b with h | rfl | h <;>
      [exact (hlt h hb heq).elim; rfl; exact (hlt h ha heq.symm).elim]
  let α : ℕ → ℂ := fun r ↦ ∏ l ∈ Finset.range r, v ((σ^[l]) i₀)
  have hα_pow (r : ℕ) : α r ^ t = 1 := by
    simp only [α, ← Finset.prod_pow]; exact Finset.prod_eq_one fun l _ ↦ hv _
  have hv_ne (j : Fin m) : v j ≠ 0 := fun h0 ↦
    zero_ne_one (by rw [← hv j, h0, zero_pow ht.ne'])
  have hα_ne (r : ℕ) : α r ≠ 0 := fun h0 ↦
    zero_ne_one (by rw [← hα_pow r, h0, zero_pow ht.ne'])
  refine ⟨c, α c, hc_pos, hα_pow c, fun ω hω ↦ ?_⟩
  let x : Fin m → ℂ := fun j ↦
    if hmem : ∃ r : Fin c, (σ^[r.val]) i₀ = j then
      ω ^ (Classical.choose hmem).val * (α (Classical.choose hmem).val)⁻¹
    else 0
  have hx_orb (r : ℕ) (hr : r < c) : x ((σ^[r]) i₀) = ω ^ r * (α r)⁻¹ := by
    have hmem : ∃ r' : Fin c, (σ^[r'.val]) i₀ = (σ^[r]) i₀ := ⟨⟨r, hr⟩, rfl⟩
    have hchoose : (Classical.choose hmem).val = r :=
      hinj (Classical.choose hmem).isLt hr (Classical.choose_spec hmem)
    simp only [x, hmem, ↓reduceDIte, hchoose]
  have hx0 : x i₀ = 1 := by simpa [α] using hx_orb 0 hc_pos
  have hx_ne : x ≠ 0 := fun h0 ↦ zero_ne_one (by rw [← hx0, h0, Pi.zero_apply])
  refine ⟨x, hx_ne, funext fun j ↦ ?_⟩
  rw [hW_mulVec, Pi.smul_apply, smul_eq_mul]
  by_cases hmem : ∃ r : Fin c, (σ^[r.val]) i₀ = j
  · rcases hmem with ⟨⟨r, hr⟩, rfl⟩
    dsimp only
    rw [hx_orb r hr,
      show σ ((σ^[r]) i₀) = (σ^[r + 1]) i₀ from (Function.iterate_succ_apply' σ r i₀).symm]
    by_cases hr1 : r + 1 < c
    · have hα_succ : α (r + 1) = α r * v ((σ^[r]) i₀) := Finset.prod_range_succ _ r
      rw [hx_orb (r + 1) hr1, hα_succ, mul_inv, pow_succ]
      field_simp [hv_ne _, hα_ne r]
    · have hrc : r + 1 = c := by omega
      have hα_c : α c = α r * v ((σ^[r]) i₀) := by rw [← hrc]; exact Finset.prod_range_succ _ r
      have hω_c : α c = ω * ω ^ r := by rw [← hω, ← hrc, pow_succ']
      rw [hrc, hc_eq, hx0, mul_one]
      field_simp [hα_ne r]
      rw [mul_comm (v _), ← hα_c, hω_c, mul_comm]
  · have hmem_σ : ¬ ∃ r : Fin c, (σ^[r.val]) i₀ = σ j := by
      rintro ⟨⟨r, hr⟩, hr_eq⟩
      have hstep : ∃ k < c, σ ((σ^[k]) i₀) = σ j := by
        rcases Nat.eq_zero_or_pos r with rfl | hrp
        · exact ⟨c - 1, Nat.sub_lt hc_pos Nat.one_pos, by
            rw [← Function.iterate_succ_apply' σ _ i₀, Nat.succ_eq_add_one,
              Nat.sub_add_cancel hc_pos, hc_eq]; simpa using hr_eq⟩
        · exact ⟨r - 1, by omega, by
            rw [← Function.iterate_succ_apply' σ _ i₀, Nat.succ_eq_add_one,
              Nat.sub_add_cancel hrp, hr_eq]⟩
      obtain ⟨k, hk, heq⟩ := hstep
      exact hmem ⟨⟨k, hk⟩, σ.injective heq⟩
    simp [x, hmem, hmem_σ]

private lemma eq_one_of_pow_coprime {δ : ℂ} {a b : ℕ} (ha : δ ^ a = 1) (hb : δ ^ b = 1)
    (hcop : a.Coprime b) : δ = 1 := by
  have hdiv : orderOf δ ∣ Nat.gcd a b :=
    Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr ha) (orderOf_dvd_iff_pow_eq_one.mpr hb)
  rw [hcop.gcd_eq_one] at hdiv
  simpa [Nat.eq_one_of_dvd_one hdiv] using pow_orderOf_eq_one δ

/-- Forward implication of the monomial characterization: if $k, t, m > 0$ and $(U, Z)$ is a
$(k, t)$-amiable pair on `Fin m` with $U$ a generalized permutation matrix, then
$\mathrm{rad}(k) \mid t$. -/
theorem IsAmiablePair.radical_dvd_of_isGeneralizedPermutation {k t m : ℕ}
    {U Z : Matrix (Fin m) (Fin m) ℂ} (h : IsAmiablePair k t U Z) (hk : 0 < k) (ht : 0 < t)
    (hm : 0 < m) (hU : U.IsGeneralizedPermutation) :
    UniqueFactorizationMonoid.radical k ∣ t := by
  rw [Nat.radical_dvd_iff ht.ne']
  intro p hp_mem
  obtain ⟨hp, hpk, _⟩ := Nat.mem_primeFactors.mp hp_mem
  rw [Nat.mem_primeFactors]
  refine ⟨hp, ?_, ht.ne'⟩
  by_contra hpt
  set a := k.factorization p
  have ha_pos : 0 < a := (hp.dvd_iff_one_le_factorization hk.ne').mp hpk
  obtain ⟨c, δ, hc_pos, hδ_t, hcycle⟩ := cycle_eigenvector_of_isRootMonomial ht hm
    ((h.isRootMonomial_of_isGeneralizedPermutation hk hm hU).pow _)
  have hdeg : (Polynomial.X ^ c - Polynomial.C δ : ℂ[X]).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C hc_pos δ]; exact_mod_cast hc_pos.ne'
  obtain ⟨ω₀, hω₀_eval⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ _ hdeg
  have hω₀_pow : ω₀ ^ c = δ := by simpa [sub_eq_zero] using hω₀_eval
  obtain ⟨x₀, hx₀_ne, hx₀_eig⟩ := hcycle ω₀ hω₀_pow
  have hω₀_prim : IsPrimitiveRoot ω₀ (p ^ a) :=
    isPrimitiveRoot_eigenvalue_pow_ordProj hk h.isFlatPair.aeval_cyclotomic hx₀_ne hx₀_eig
  have hδ_pa : δ ^ (p ^ a) = 1 := by
    rw [← hω₀_pow, ← pow_mul, mul_comm, pow_mul, hω₀_prim.pow_eq_one, one_pow]
  have hδ_one : δ = 1 :=
    eq_one_of_pow_coprime hδ_pa hδ_t ((hp.coprime_iff_not_dvd.mpr hpt).pow_left a)
  obtain ⟨x₁, hx₁_ne, hx₁_eig⟩ := hcycle 1 (by rw [one_pow, hδ_one])
  have h1_prim : IsPrimitiveRoot (1 : ℂ) (p ^ a) :=
    isPrimitiveRoot_eigenvalue_pow_ordProj hk h.isFlatPair.aeval_cyclotomic hx₁_ne hx₁_eig
  have hle_one : p ^ a ≤ 1 := Nat.le_of_dvd Nat.one_pos (h1_prim.dvd_of_pow_eq_one 1 (one_pow 1))
  have hgt_one : 1 < p ^ a := one_lt_pow₀ hp.one_lt ha_pos.ne'
  omega

/-- Converse of the monomial characterization: for $k, t > 0$ with $\mathrm{rad}(k) \mid t$, there
exists a $(k, t)$-amiable pair $(U, Z)$ of positive size $m$ such that $U$ is a generalized
permutation matrix. -/
theorem exists_isAmiablePair_isGeneralizedPermutation_of_radical_dvd {k t : ℕ}
    (hk : 0 < k) (ht : 0 < t) (hrad : UniqueFactorizationMonoid.radical k ∣ t) :
    ∃ m > 0, ∃ U Z : Matrix (Fin m) (Fin m) ℂ,
      IsAmiablePair k t U Z ∧ U.IsGeneralizedPermutation := by
  set r := UniqueFactorizationMonoid.radical k
  have hr_pos : 0 < r := Nat.radical_pos k
  obtain ⟨q₀, hkq⟩ := (UniqueFactorizationMonoid.radical_dvd_self : r ∣ k)
  have hq₀_pos : 0 < q₀ := by rcases Nat.eq_zero_or_pos q₀ with rfl | hpos <;> [omega; exact hpos]
  have hq₀_primes : ∀ p : ℕ, p.Prime → p ∣ q₀ → p ∣ r := fun p hp hpq ↦
    Nat.dvd_of_mem_primeFactors (by
      rw [Nat.primeFactors_radical]
      exact Nat.mem_primeFactors.mpr ⟨hp, hkq ▸ dvd_mul_of_dvd_right hpq r, hk.ne'⟩)
  have hrec : ∀ q : ℕ, 0 < q → (∀ p : ℕ, p.Prime → p ∣ q → p ∣ r) →
      ∃ m > 0, ∃ U Z : Matrix (Fin m) (Fin m) ℂ,
        IsAmiablePair (r * q) t U Z ∧ IsRootMonomial t U := by
    intro q
    induction q using Nat.strong_induction_on with
    | ind q ih =>
      intro hq_pos hq_pr
      by_cases hq1 : q = 1
      · subst hq1
        exact ⟨1, Nat.one_pos, (baseAmiablePairOfDvd hr_pos hrad).U,
          (baseAmiablePairOfDvd hr_pos hrad).Z,
          by rw [mul_one]; exact (baseAmiablePairOfDvd hr_pos hrad).isAmiablePair,
          isRootMonomial_baseAmiablePairOfDvd hr_pos hrad⟩
      · set p := q.minFac
        have hp : p.Prime := Nat.minFac_prime hq1
        obtain ⟨q', hqq'⟩ := Nat.minFac_dvd q
        have hq'_pos : 0 < q' := by
          rcases Nat.eq_zero_or_pos q' with rfl | hpos <;> [omega; exact hpos]
        have hq'_lt : q' < q := hqq' ▸ lt_mul_of_one_lt_left hq'_pos hp.one_lt
        obtain ⟨m', hm'_pos, U', Z', hpair', hmono'⟩ := ih q' hq'_lt hq'_pos
          fun l hl hlq' ↦ hq_pr l hl (hqq' ▸ dvd_mul_of_dvd_right hlq' p)
        have hpr : p ∣ r := hq_pr p hp (Nat.minFac_dvd q)
        have hlift := hpair'.blockCyclicLift hp (Nat.mul_pos hr_pos hq'_pos) ht
          (dvd_mul_of_dvd_left hpr q') (hpr.trans hrad)
        rw [show p * (r * q') = r * q by rw [← mul_assoc, mul_comm p r, mul_assoc, ← hqq']] at hlift
        exact ⟨p * m', Nat.mul_pos hp.pos hm'_pos, blockCyclicLiftU p U',
          blockCyclicLiftZ p Z', hlift, hmono'.blockCyclicLiftU hp.pos⟩
  obtain ⟨m, hm, U, Z, hpair, hmono⟩ := hrec q₀ hq₀_pos hq₀_primes
  rw [← hkq] at hpair
  exact ⟨m, hm, U, Z, hpair, hmono.isGeneralizedPermutation ht⟩

/-- For $k, t > 0$, there exists a $(k, t)$-amiable pair $(U, Z)$ of positive size $m$ with $U$ a
generalized permutation matrix if and only if $\mathrm{rad}(k) \mid t$. -/
theorem exists_isAmiablePair_isGeneralizedPermutation_iff_radical_dvd {k t : ℕ}
    (hk : 0 < k) (ht : 0 < t) :
    (∃ m > 0, ∃ U Z : Matrix (Fin m) (Fin m) ℂ,
      IsAmiablePair k t U Z ∧ U.IsGeneralizedPermutation) ↔
      UniqueFactorizationMonoid.radical k ∣ t :=
  ⟨fun ⟨_, hm, _, _, hpair, hU⟩ ↦ hpair.radical_dvd_of_isGeneralizedPermutation hk ht hm hU,
    exists_isAmiablePair_isGeneralizedPermutation_of_radical_dvd hk ht⟩

/-- `TauCeti.monomialGroup` formulation of the monomial characterization: for $k, t > 0$, there
exists a $(k, t)$-amiable pair $(U, Z)$ of positive size $m$ with `Matrix.toLin' U` lying in
`TauCeti.monomialGroup ℂ (Fin m)` if and only if $\mathrm{rad}(k) \mid t$. -/
theorem exists_isAmiablePair_mem_monomialGroup_iff_radical_dvd {k t : ℕ}
    (hk : 0 < k) (ht : 0 < t) :
    (∃ m > 0, ∃ U Z : Matrix (Fin m) (Fin m) ℂ, IsAmiablePair k t U Z ∧
      ∃ f ∈ TauCeti.monomialGroup ℂ (Fin m), Matrix.toLin' U = f.toLinearMap) ↔
      UniqueFactorizationMonoid.radical k ∣ t := by
  rw [← exists_isAmiablePair_isGeneralizedPermutation_iff_radical_dvd hk ht]
  exact ⟨fun ⟨m, hm, U, Z, hpair, hmono⟩ ↦ ⟨m, hm, U, Z, hpair,
      isGeneralizedPermutation_iff_mem_monomialGroup_and_mem_unitaryGroup.mpr
        ⟨hmono, hpair.isFlatPair.mem_unitaryGroup⟩⟩,
    fun ⟨m, hm, U, Z, hpair, hU⟩ ↦ ⟨m, hm, U, Z, hpair, hU.exists_mem_monomialGroup⟩⟩

end MonomialCharacterization

end Papers.arxiv_2610_28394
