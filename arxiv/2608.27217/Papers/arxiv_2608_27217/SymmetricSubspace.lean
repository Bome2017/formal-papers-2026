module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oren Akresh, Jacob Beckey, "Tight Bounds
   for Purity and Product Testing from Partial Transposition", arXiv:2608.27217,
   https://arxiv.org/abs/2608.27217. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_27217.Basic
import CslibFrontier.Foundations.Data.Nat.Choose.Multichoose
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric Subspace Identities and the Single-Depolarization Trace-Norm Bound

Formalizes the permutation representation `P_d(π)`, the symmetric subspace projector
`Π_sym^{d,n}`, its dimension `D_n = C(d + n - 1, n)`, the maximally mixed symmetric state
`σ^(n) = Π_n / D_n`, partial transposition of SWAP operators, and Lemma 2
(`lem:last-leg-depolarize-trace-norm-bound`) from Oren Akresh and Jacob Beckey, *Tight Bounds
for Purity and Product Testing from Partial Transposition* (`arXiv:2608.27217`, End Matter and
Supplemental Material).

## Main definitions

* `Papers.arxiv_2608_27217.permOp`: permutation operator `P_d(π)` on `(ℂ^ι)^{⊗ n}`.
* `Papers.arxiv_2608_27217.symProj`: symmetric subspace projector `Π_n = (1/n!) ∑_π P_d(π)`.
* `Papers.arxiv_2608_27217.symDim`: dimension `D_n = Nat.multichoose d n = C(d + n - 1, n)`.
* `Papers.arxiv_2608_27217.symState`: maximally mixed state `σ^(n) = Π_n / D_n` on `∨^n(ℂ^ι)`.
* `Papers.arxiv_2608_27217.maxEntangledProj`: projector `ψ_{i,j}` onto the maximally entangled
  state between sites `i` and `j`, tensored with identity elsewhere.
* `Papers.arxiv_2608_27217.singleDepolarize`: `D_{m+1}(σ^(m+1)) = σ^(m+1) - σ^(m) ⊗ τ_d`.

## Main results

* `Papers.arxiv_2608_27217.trace_symProj`: `tr(Π_n) = D_n = C(d + n - 1, n)`.
* `Papers.arxiv_2608_27217.partialTranspose_permOp_swap`: `P_d((i j))^{Γ_{j}} = d • ψ_{i,j}`.
* `Papers.arxiv_2608_27217.posSemidef_partialTranspose_last_symState`: `(σ^(m+1))^{Γ_{m+1}} ⪰ 0`
  and `‖(σ^(m+1))^{Γ_{m+1}}‖₁ = 1`.
* `Papers.arxiv_2608_27217.half_traceNorm_partialTranspose_singleDepolarize_le`:
  Lemma 2 (`lem:last-leg-depolarize-trace-norm-bound`),
  `(1/2) ‖D_m(σ^(m))^{Γ_m}‖₁ ≤ (m - 1) / (d + m - 1)`.
-/

public section

namespace Papers.arxiv_2608_27217

open Matrix Finset Cslib.Quantum
open scoped ComplexOrder MatrixOrder

variable {ι : Type*}

/-! ### Permutation operators `P_d(π)` -/

/-- The unitary permutation operator `P_d(π)` acting on `(ℂ^ι)^{⊗ n}` by
`P_d(π) |x⟩ = |x ∘ π⁻¹⟩`, i.e., `(P_d(π))_{x,y} = δ_{x ∘ π, y}` (`main.tex` line 273). -/
def permOp (ι : Type*) [DecidableEq ι] (n : ℕ) (π : Equiv.Perm (Fin n)) :
    Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  Matrix.of fun x y => if x ∘ π = y then 1 else 0

@[simp]
theorem permOp_apply [DecidableEq ι] (n : ℕ) (π : Equiv.Perm (Fin n)) (x y : Fin n → ι) :
    permOp ι n π x y = if x ∘ π = y then 1 else 0 := by
  rfl

/-- `P_d(1) = 1`. -/
@[simp]
theorem permOp_one [DecidableEq ι] (n : ℕ) : permOp ι n 1 = 1 := by
  ext x y
  rw [permOp_apply, Matrix.one_apply]
  rfl

/-- `P_d` is a group representation: `P_d(π * σ) = P_d(π) * P_d(σ)`. -/
theorem permOp_mul [Fintype ι] [DecidableEq ι] (n : ℕ) (π σ : Equiv.Perm (Fin n)) :
    permOp ι n (π * σ) = permOp ι n π * permOp ι n σ := by
  ext x z
  rw [permOp_apply, Matrix.mul_apply]
  simp_rw [permOp_apply]
  rw [Finset.sum_eq_single (x ∘ π)]
  · simp only [↓reduceIte, one_mul]
    have hcomp : (x ∘ π) ∘ σ = x ∘ (π * σ) := rfl
    rw [hcomp]
  · intro y _ hy
    rw [ite_eq_right (Ne.symm hy), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `(P_d(π))ᴴ = P_d(π⁻¹)`. -/
theorem permOp_conjTranspose [DecidableEq ι] (n : ℕ) (π : Equiv.Perm (Fin n)) :
    (permOp ι n π)ᴴ = permOp ι n π⁻¹ := by
  ext x y
  rw [Matrix.conjTranspose_apply, permOp_apply, permOp_apply]
  have hiff : y ∘ ⇑π = x ↔ x ∘ ⇑(π⁻¹) = y := by
    constructor
    · intro h; subst h; funext i; simp
    · intro h; subst h; funext i; simp
  by_cases h : y ∘ ⇑π = x
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h), star_one]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h), star_zero]

/-- Every permutation operator `P_d(π)` is unitary. -/
theorem permOp_mem_unitaryGroup [Fintype ι] [DecidableEq ι] (n : ℕ) (π : Equiv.Perm (Fin n)) :
    permOp ι n π ∈ unitaryGroup (Fin n → ι) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, permOp_conjTranspose, ← permOp_mul,
    mul_inv_cancel, permOp_one]

/-- Entrywise formula for conjugation by `P_d(π)`:
`(P_d(π) X P_d(π)ᴴ)_{x,y} = X_{x ∘ π, y ∘ π}`. -/
theorem conj_permOp_apply [Fintype ι] [DecidableEq ι] {n : ℕ} (π : Equiv.Perm (Fin n))
    (X : Matrix (Fin n → ι) (Fin n → ι) ℂ) (x y : Fin n → ι) :
    (permOp ι n π * X * (permOp ι n π)ᴴ) x y = X (x ∘ π) (y ∘ π) := by
  rw [permOp_conjTranspose, Matrix.mul_apply]
  have hleft : ∀ z, (permOp ι n π * X) x z = X (x ∘ π) z := by
    intro z
    rw [Matrix.mul_apply]
    simp_rw [permOp_apply]
    rw [Finset.sum_eq_single (x ∘ π)]
    · simp
    · intro w _ hw
      rw [ite_eq_right (Ne.symm hw), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp_rw [hleft, permOp_apply]
  rw [Finset.sum_eq_single (y ∘ ⇑π)]
  · have hcomp : (y ∘ ⇑π) ∘ ⇑(π⁻¹) = y := by funext i; simp
    rw [ite_eq_left hcomp, mul_one]
  · intro z _ hz
    have hne : z ∘ ⇑(π⁻¹) ≠ y := by
      intro h
      apply hz
      funext i
      have hi := congrFun h (π i)
      simpa using hi
    rw [ite_eq_right hne, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Partial transposition intertwines conjugation by `P_d(π)` with relabeling of sites. -/
theorem partialTranspose_conj_permOp [Fintype ι] [DecidableEq ι] {n : ℕ}
    (S : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (X : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    partialTranspose S (permOp ι n π * X * (permOp ι n π)ᴴ) =
      permOp ι n π * partialTranspose (S.map π.symm.toEmbedding) X * (permOp ι n π)ᴴ := by
  ext x y
  rw [partialTranspose_apply, conj_permOp_apply, conj_permOp_apply, partialTranspose_apply]
  have h1 : swapOn S x y ∘ ⇑π = swapOn (S.map π.symm.toEmbedding) (x ∘ ⇑π) (y ∘ ⇑π) := by
    funext i
    simp only [Function.comp_apply, swapOn_apply, Finset.mem_map, Equiv.coe_toEmbedding]
    have hiff : π i ∈ S ↔ ∃ a ∈ S, π.symm a = i := by
      constructor
      · intro h; exact ⟨π i, h, by simp⟩
      · rintro ⟨a, ha, rfl⟩; simpa using ha
    by_cases h : π i ∈ S
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
  have h2 : swapOn S y x ∘ ⇑π = swapOn (S.map π.symm.toEmbedding) (y ∘ ⇑π) (x ∘ ⇑π) := by
    funext i
    simp only [Function.comp_apply, swapOn_apply, Finset.mem_map, Equiv.coe_toEmbedding]
    have hiff : π i ∈ S ↔ ∃ a ∈ S, π.symm a = i := by
      constructor
      · intro h; exact ⟨π i, h, by simp⟩
      · rintro ⟨a, ha, rfl⟩; simpa using ha
    by_cases h : π i ∈ S
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
  rw [h1, h2]

/-- Conjugation by a permutation operator preserves the PPT-BOTH property of an effect. -/
theorem IsPPTBothEffect.conj_permOp [Fintype ι] [DecidableEq ι] {n : ℕ}
    {M : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hM : IsPPTBothEffect M) (π : Equiv.Perm (Fin n)) :
    IsPPTBothEffect (permOp ι n π * M * (permOp ι n π)ᴴ) := by
  rw [isPPTBothEffect_iff] at hM ⊢
  intro S
  have hU : permOp ι n π * (permOp ι n π)ᴴ = 1 :=
    (mem_unitaryGroup_iff).mp (permOp_mem_unitaryGroup n π)
  rw [partialTranspose_conj_permOp]
  constructor
  · exact (hM (S.map π.symm.toEmbedding)).1.mul_mul_conjTranspose_same _
  · have hsub : (1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) -
        permOp ι n π * partialTranspose (S.map π.symm.toEmbedding) M * (permOp ι n π)ᴴ =
        permOp ι n π * (1 - partialTranspose (S.map π.symm.toEmbedding) M) * (permOp ι n π)ᴴ := by
      rw [mul_sub, sub_mul, Matrix.mul_one, hU]
    rw [hsub]
    exact (hM (S.map π.symm.toEmbedding)).2.mul_mul_conjTranspose_same _

/-! ### Symmetric subspace projector `Π_n` and dimension `D_n` -/

/-- The **symmetric subspace projector** `Π_n = (1 / n!) ∑_{π ∈ S_n} P_d(π)` (`main.tex`
Eq. (275)). -/
noncomputable def symProj (ι : Type*) [DecidableEq ι] (n : ℕ) :
    Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  ((Nat.factorial n : ℂ)⁻¹) • ∑ π : Equiv.Perm (Fin n), permOp ι n π

/-- Entrywise formula for `symProj ι n`. -/
theorem symProj_apply [DecidableEq ι] (n : ℕ) (x y : Fin n → ι) :
    symProj ι n x y =
      ((Nat.factorial n : ℂ)⁻¹) *
        ∑ π : Equiv.Perm (Fin n), if x ∘ ⇑π = y then (1 : ℂ) else 0 := by
  simp only [symProj, Matrix.smul_apply, Matrix.sum_apply, permOp_apply, smul_eq_mul]

/-- The dimension of the symmetric subspace `∨^n(ℂ^d)`, given by `D_n = C(d + n - 1, n)`
(`main.tex` Eq. (279)). -/
def symDim (d n : ℕ) : ℕ :=
  Nat.multichoose d n

/-- `symDim d n = (d + n - 1).choose n` (`main.tex` Eq. (279)). -/
theorem symDim_eq_choose (d n : ℕ) : symDim d n = (d + n - 1).choose n :=
  Nat.multichoose_eq d n

/-- `symDim d 0 = 1`. -/
@[simp]
theorem symDim_zero (d : ℕ) : symDim d 0 = 1 :=
  Nat.multichoose_zero_right d

/-- `symDim d 1 = d`. -/
@[simp]
theorem symDim_one (d : ℕ) : symDim d 1 = d :=
  Nat.multichoose_one_right d

/-- Recurrence `D_{m+1} * (m + 1) = D_m * (d + m)`. -/
theorem symDim_succ_mul (d m : ℕ) :
    symDim d (m + 1) * (m + 1) = symDim d m * (d + m) :=
  Nat.multichoose_succ_mul d m

/-- `symDim d n` is positive whenever `1 ≤ d`. -/
theorem symDim_pos {d : ℕ} (hd : 1 ≤ d) (n : ℕ) : 0 < symDim d n := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hmul := symDim_succ_mul d m
    have hrhs : 0 < symDim d m * (d + m) := Nat.mul_pos ih (by omega)
    rw [← hmul] at hrhs
    exact Nat.pos_of_mul_pos_right hrhs

/-- Left-multiplication of `Π_n` by any permutation operator leaves `Π_n` invariant. -/
theorem permOp_mul_symProj [Fintype ι] [DecidableEq ι] (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permOp ι n σ * symProj ι n = symProj ι n := by
  simp only [symProj, Matrix.mul_smul, Finset.mul_sum]
  congr 1
  simp_rw [← permOp_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun _ => rfl

/-- Right-multiplication of `Π_n` by any permutation operator leaves `Π_n` invariant. -/
theorem symProj_mul_permOp [Fintype ι] [DecidableEq ι] (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    symProj ι n * permOp ι n σ = symProj ι n := by
  simp only [symProj, Matrix.smul_mul, Finset.sum_mul]
  congr 1
  simp_rw [← permOp_mul]
  exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun _ => rfl

/-- `Π_n` is invariant under conjugation by any permutation operator. -/
theorem conj_permOp_symProj [Fintype ι] [DecidableEq ι] (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permOp ι n σ * symProj ι n * (permOp ι n σ)ᴴ = symProj ι n := by
  rw [permOp_mul_symProj, permOp_conjTranspose, symProj_mul_permOp]

/-- `Π_n` is Hermitian. -/
theorem isHermitian_symProj [DecidableEq ι] (n : ℕ) : (symProj ι n).IsHermitian := by
  rw [IsHermitian, symProj, conjTranspose_smul, star_inv₀, Complex.star_def, Complex.conj_natCast,
    conjTranspose_sum]
  congr 1
  simp_rw [permOp_conjTranspose]
  exact Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun _ => rfl

/-- `Π_n` is idempotent: `Π_n * Π_n = Π_n`. -/
theorem symProj_mul_self [Fintype ι] [DecidableEq ι] (n : ℕ) :
    symProj ι n * symProj ι n = symProj ι n := by
  conv_lhs => arg 1; rw [symProj]
  rw [Matrix.smul_mul, Finset.sum_mul]
  simp_rw [permOp_mul_symProj]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hfac : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [inv_mul_cancel₀ hfac, one_smul]

/-- `Π_n` is positive semidefinite. -/
theorem posSemidef_symProj [Finite ι] [DecidableEq ι] (n : ℕ) :
    (symProj ι n).PosSemidef := by
  have := Fintype.ofFinite ι
  have heq : symProj ι n = (symProj ι n)ᴴ * symProj ι n := by
    rw [(isHermitian_symProj n).eq, symProj_mul_self]
  rw [heq]
  exact posSemidef_conjTranspose_mul_self (symProj ι n)

/-- `Π_0 = 1`. -/
@[simp]
theorem symProj_zero [DecidableEq ι] : symProj ι 0 = 1 := by
  ext x y
  simp [symProj]

/-- `Π_1 = 1`. -/
@[simp]
theorem symProj_one [DecidableEq ι] : symProj ι 1 = 1 := by
  ext x y
  simp [symProj]

/-! ### Coset decomposition of `Π_{m+1}` and trace formula `tr(Π_n) = D_n` -/

/-- Embed `S_m` into `S_{m+1}` by fixing the last coordinate `Fin.last m`. -/
def embedPermLast {m : ℕ} (π' : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.lastCases (Fin.last m) (fun j => Fin.castSucc (π' j))
  invFun := Fin.lastCases (Fin.last m) (fun j => Fin.castSucc (π'.symm j))
  left_inv i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp
  right_inv i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp

@[simp]
theorem embedPermLast_last {m : ℕ} (π' : Equiv.Perm (Fin m)) :
    embedPermLast π' (Fin.last m) = Fin.last m := by
  simp [embedPermLast]

@[simp]
theorem embedPermLast_castSucc {m : ℕ} (π' : Equiv.Perm (Fin m)) (j : Fin m) :
    embedPermLast π' (Fin.castSucc j) = Fin.castSucc (π' j) := by
  simp [embedPermLast]

@[simp]
theorem embedPermLast_symm_last {m : ℕ} (π' : Equiv.Perm (Fin m)) :
    (embedPermLast π').symm (Fin.last m) = Fin.last m := by
  simp [embedPermLast]

/-- Helper: `{j : Fin (m + 1) | m ≤ j.1} = {Fin.last m}`. -/
private theorem filter_ge_eq_singleton_last (m : ℕ) :
    (Finset.univ.filter fun j : Fin (m + 1) => m ≤ j.1) = {Fin.last m} := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h
    apply Fin.ext
    rw [Fin.val_last]
    omega
  · intro h
    subst h
    simp

/-- `P_d(embedPermLast π') = P_d(π') ⊗ 1` (via `tensorWithTail`). -/
theorem permOp_embedPermLast [DecidableEq ι] {m : ℕ} (π' : Equiv.Perm (Fin m)) :
    permOp ι (m + 1) (embedPermLast π') =
      tensorWithTail (Nat.le_succ m) (permOp ι m π') 1 := by
  ext x y
  rw [permOp_apply, tensorWithTail_apply, permOp_apply, filter_ge_eq_singleton_last,
    Finset.prod_singleton, Matrix.one_apply]
  have hiff : x ∘ ⇑(embedPermLast π') = y ↔
      (fun i : Fin m => x (Fin.castLE (Nat.le_succ m) i)) ∘ ⇑π' =
        (fun i : Fin m => y (Fin.castLE (Nat.le_succ m) i)) ∧
      x (Fin.last m) = y (Fin.last m) := by
    constructor
    · intro h
      refine ⟨funext fun i => ?_, ?_⟩
      · have hi := congrFun h (Fin.castSucc i)
        change x (Fin.castSucc (π' i)) = y (Fin.castSucc i)
        simpa only [Function.comp_apply, embedPermLast_castSucc] using hi
      · have hl := congrFun h (Fin.last m)
        simpa only [Function.comp_apply, embedPermLast_last] using hl
    · rintro ⟨h1, h2⟩
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa only [Function.comp_apply, embedPermLast_last] using h2
      · have hi := congrFun h1 i
        change x (embedPermLast π' (Fin.castSucc i)) = y (Fin.castSucc i)
        rw [embedPermLast_castSucc]
        exact hi
  by_cases h : x ∘ ⇑(embedPermLast π') = y
  · obtain ⟨h1, h2⟩ := hiff.mp h
    rw [ite_eq_left h, ite_eq_left h1, ite_eq_left h2, one_mul]
  · rw [ite_eq_right h]
    by_cases h1 : (fun i : Fin m => x (Fin.castLE (Nat.le_succ m) i)) ∘ ⇑π' =
        (fun i : Fin m => y (Fin.castLE (Nat.le_succ m) i))
    · have h2 : x (Fin.last m) ≠ y (Fin.last m) := fun h2 => h (hiff.mpr ⟨h1, h2⟩)
      rw [ite_eq_left h1, ite_eq_right h2, one_mul]
    · rw [ite_eq_right h1, zero_mul]

/-- Restrict a permutation of `Fin (m + 1)` fixing `Fin.last m` to a permutation of `Fin m`. -/
private def restrictPermLast {m : ℕ} (τ : Equiv.Perm (Fin (m + 1)))
    (hτ : τ (Fin.last m) = Fin.last m) : Equiv.Perm (Fin m) where
  toFun j :=
    ⟨(τ (Fin.castSucc j)).1, by
      have hne : τ (Fin.castSucc j) ≠ Fin.last m := by
        intro h
        exact Fin.castSucc_ne_last j (τ.injective (h.trans hτ.symm))
      have hlt := (τ (Fin.castSucc j)).2
      have hne' : (τ (Fin.castSucc j)).1 ≠ m :=
        fun h => hne (Fin.ext (h.trans (Fin.val_last m).symm))
      omega⟩
  invFun j :=
    ⟨(τ.symm (Fin.castSucc j)).1, by
      have hτ' : τ.symm (Fin.last m) = Fin.last m := τ.injective (by simp [hτ])
      have hne : τ.symm (Fin.castSucc j) ≠ Fin.last m := by
        intro h
        exact Fin.castSucc_ne_last j (τ.symm.injective (h.trans hτ'.symm))
      have hlt := (τ.symm (Fin.castSucc j)).2
      have hne' : (τ.symm (Fin.castSucc j)).1 ≠ m :=
        fun h => hne (Fin.ext (h.trans (Fin.val_last m).symm))
      omega⟩
  left_inv j := by
    apply Fin.ext
    change (τ.symm (τ (Fin.castSucc j))).1 = j.1
    simp
  right_inv j := by
    apply Fin.ext
    change (τ (τ.symm (Fin.castSucc j))).1 = j.1
    simp

private theorem embedPermLast_restrictPermLast {m : ℕ} (τ : Equiv.Perm (Fin (m + 1)))
    (hτ : τ (Fin.last m) = Fin.last m) :
    embedPermLast (restrictPermLast τ hτ) = τ := by
  ext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp [hτ]
  · simp [restrictPermLast]

/-- Right-coset decomposition `S_m × Fin (m + 1) ≃ S_{m+1}` via
`(π', i) ↦ embedPermLast π' * swap i (last m)`. -/
def permLastCosetEquiv (m : ℕ) :
    Equiv.Perm (Fin m) × Fin (m + 1) ≃ Equiv.Perm (Fin (m + 1)) where
  toFun p := embedPermLast p.1 * Equiv.swap p.2 (Fin.last m)
  invFun π :=
    (restrictPermLast (π * Equiv.swap (π.symm (Fin.last m)) (Fin.last m)) (by simp),
      π.symm (Fin.last m))
  left_inv p := by
    rcases p with ⟨π', i⟩
    have hi : (embedPermLast π' * Equiv.swap i (Fin.last m)).symm (Fin.last m) = i := by
      change (Equiv.swap i (Fin.last m) * (embedPermLast π').symm) (Fin.last m) = i
      simp
    ext : 1
    · ext j
      simp only [hi, restrictPermLast, Equiv.coe_fn_mk]
      rw [mul_assoc, Equiv.swap_mul_self, mul_one]
      simp
    · exact hi
  right_inv π := by
    dsimp only
    rw [embedPermLast_restrictPermLast, mul_assoc, Equiv.swap_mul_self, mul_one]

/-- Coset expansion of the symmetric subspace projector (`main.tex` Eq. (326), Eq. (436)):
`Π_{m+1} = (1 / (m + 1)) (Π_m ⊗ 1) (1 + ∑_{i < m} P_d((i, m)))`. -/
theorem symProj_succ [Fintype ι] [DecidableEq ι] (m : ℕ) :
    symProj ι (m + 1) =
      ((m + 1 : ℂ)⁻¹) •
        (tensorWithTail (Nat.le_succ m) (symProj ι m) 1 *
          (1 + ∑ i : Fin m, permOp ι (m + 1) (Equiv.swap (Fin.castSucc i) (Fin.last m)))) := by
  have hsum_perm :
      ∑ π : Equiv.Perm (Fin (m + 1)), permOp ι (m + 1) π =
        (∑ π' : Equiv.Perm (Fin m), tensorWithTail (Nat.le_succ m) (permOp ι m π') 1) *
          (1 + ∑ i : Fin m, permOp ι (m + 1) (Equiv.swap (Fin.castSucc i) (Fin.last m))) := by
    rw [← Fintype.sum_equiv (permLastCosetEquiv m) _ _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ π' : Equiv.Perm (Fin m),
        (∑ i : Fin (m + 1), permOp ι (m + 1) (permLastCosetEquiv m (π', i))) =
          tensorWithTail (Nat.le_succ m) (permOp ι m π') 1 *
            (1 + ∑ i : Fin m, permOp ι (m + 1) (Equiv.swap (Fin.castSucc i) (Fin.last m))) := by
      intro π'
      simp only [permLastCosetEquiv, Equiv.coe_fn_mk, permOp_mul, permOp_embedPermLast]
      rw [← Finset.mul_sum, Fin.sum_univ_castSucc, Equiv.swap_self]
      have hrefl : (Equiv.refl (Fin (m + 1))) = (1 : Equiv.Perm (Fin (m + 1))) := rfl
      rw [hrefl, permOp_one, add_comm _ (1 : Matrix (Fin (m + 1) → ι) (Fin (m + 1) → ι) ℂ)]
    simp_rw [hinner]
    rw [← Finset.sum_mul]
  have htail_sym :
      tensorWithTail (Nat.le_succ m) (symProj ι m) 1 =
        ((Nat.factorial m : ℂ)⁻¹) •
          ∑ π' : Equiv.Perm (Fin m), tensorWithTail (Nat.le_succ m) (permOp ι m π') 1 := by
    rw [symProj, tensorWithTail_smul, tensorWithTail_sum]
  rw [symProj, hsum_perm, htail_sym, Matrix.smul_mul, smul_smul, Nat.factorial_succ]
  push_cast
  rw [mul_inv]

/-- Auxiliary trace computation: `tr((B ⊗ 1) * P_d((i, m))) = tr(B)` for any `B` on `m` sites
and `i : Fin m`. -/
private theorem trace_tensorWithTail_one_mul_permOp_swap [Fintype ι] [DecidableEq ι] {m : ℕ}
    (B : Matrix (Fin m → ι) (Fin m → ι) ℂ) (i : Fin m) :
    (tensorWithTail (Nat.le_succ m) B 1 *
      permOp ι (m + 1) (Equiv.swap (Fin.castSucc i) (Fin.last m))).trace = B.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, tensorWithTail_apply,
    filter_ge_eq_singleton_last, Finset.prod_singleton, Matrix.one_apply, permOp_apply]
  have hinner : ∀ x : Fin (m + 1) → ι,
      (∑ z : Fin (m + 1) → ι,
        B (fun k => x (Fin.castLE (Nat.le_succ m) k))
          (fun k => z (Fin.castLE (Nat.le_succ m) k)) *
          (if x (Fin.last m) = z (Fin.last m) then (1 : ℂ) else 0) *
          (if z ∘ Equiv.swap (Fin.castSucc i) (Fin.last m) = x then 1 else 0)) =
      if x (Fin.last m) = x (Fin.castSucc i) then
        B (fun k => x (Fin.castSucc k)) (fun k => x (Fin.castSucc k))
      else 0 := by
    intro x
    set z₀ : Fin (m + 1) → ι := x ∘ Equiv.swap (Fin.castSucc i) (Fin.last m)
    rw [Finset.sum_eq_single z₀]
    · have hz0 : z₀ ∘ Equiv.swap (Fin.castSucc i) (Fin.last m) = x := by
        funext k; simp [z₀]
      have hz0_last : z₀ (Fin.last m) = x (Fin.castSucc i) := by simp [z₀]
      rw [ite_eq_left hz0, mul_one, hz0_last]
      by_cases hxeq : x (Fin.last m) = x (Fin.castSucc i)
      · rw [ite_eq_left hxeq, ite_eq_left hxeq, mul_one]
        have hz0_cast : (fun k : Fin m => z₀ (Fin.castLE (Nat.le_succ m) k)) =
            (fun k : Fin m => x (Fin.castSucc k)) := by
          funext k
          change x (Equiv.swap (Fin.castSucc i) (Fin.last m) (Fin.castSucc k)) =
            x (Fin.castSucc k)
          by_cases hki : k = i
          · subst hki; simp [hxeq]
          · have h1 : Fin.castSucc k ≠ Fin.castSucc i := fun h => hki (Fin.castSucc_inj.mp h)
            have h2 : Fin.castSucc k ≠ Fin.last m := Fin.castSucc_ne_last k
            rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        rw [hz0_cast]
        rfl
      · rw [ite_eq_right hxeq, ite_eq_right hxeq, mul_zero]
    · intro z _ hz
      have hne : z ∘ Equiv.swap (Fin.castSucc i) (Fin.last m) ≠ x := by
        intro h
        apply hz
        funext k
        have hk := congrFun h (Equiv.swap (Fin.castSucc i) (Fin.last m) k)
        simpa [z₀] using hk
      rw [ite_eq_right hne, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  let e : (Fin (m + 1) → ι) ≃ (Fin m → ι) × ι :=
    { toFun := fun x => (fun k => x (Fin.castSucc k), x (Fin.last m))
      invFun := fun p => Fin.lastCases p.2 p.1
      left_inv := fun x => by
        funext j; refine Fin.lastCases ?_ (fun k => ?_) j <;> simp
      right_inv := fun p => by
        ext k <;> simp }
  have hsum :
      (∑ x : Fin (m + 1) → ι,
        if x (Fin.last m) = x (Fin.castSucc i) then
          B (fun k => x (Fin.castSucc k)) (fun k => x (Fin.castSucc k))
        else 0) =
      ∑ p : (Fin m → ι) × ι, if p.2 = p.1 i then B p.1 p.1 else 0 :=
    Fintype.sum_equiv e _ _ fun _ => rfl
  rw [hsum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_eq_single (x' i)]
  · simp
  · intro a _ ha; exact ite_eq_right ha
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The trace of `Π_n` equals `D_n = C(d + n - 1, n)` (`main.tex` Eq. (279), line 399). -/
theorem trace_symProj [Fintype ι] [DecidableEq ι] (n : ℕ) :
    (symProj ι n).trace = (symDim (Fintype.card ι) n : ℂ) := by
  induction n with
  | zero =>
    rw [symProj_zero, trace_one, Fintype.card_fun, Fintype.card_fin, pow_zero]
    simp
  | succ m ih =>
    have hsub : m + 1 - m = 1 := by omega
    rw [symProj_succ, trace_smul, smul_eq_mul, mul_add, trace_add, Matrix.mul_one,
      trace_tensorWithTail, ih, trace_one, hsub, pow_one, Finset.mul_sum, trace_sum]
    simp_rw [trace_tensorWithTail_one_mul_permOp_swap, ih]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hrec : (symDim (Fintype.card ι) (m + 1) : ℂ) * ((m : ℂ) + 1) =
        (symDim (Fintype.card ι) m : ℂ) * ((Fintype.card ι : ℂ) + m) := by
      exact_mod_cast symDim_succ_mul (Fintype.card ι) m
    have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    calc
      ((m + 1 : ℂ)⁻¹) *
          ((symDim (Fintype.card ι) m : ℂ) * (Fintype.card ι : ℂ) +
            (m : ℂ) * (symDim (Fintype.card ι) m : ℂ))
          = ((m : ℂ) + 1)⁻¹ *
              ((symDim (Fintype.card ι) m : ℂ) * ((Fintype.card ι : ℂ) + m)) := by ring
      _ = ((m : ℂ) + 1)⁻¹ * ((symDim (Fintype.card ι) (m + 1) : ℂ) * ((m : ℂ) + 1)) := by
            rw [← hrec]
      _ = (symDim (Fintype.card ι) (m + 1) : ℂ) := by field_simp [hm1]

/-! ### Maximally mixed symmetric state `σ^(n)` -/

/-- The **maximally mixed state on the symmetric subspace**, `σ^(n) = Π_n / D_n` (`main.tex`
Eq. (159), line 281). -/
noncomputable def symState (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  ((symDim (Fintype.card ι) n : ℂ)⁻¹) • symProj ι n

/-- Formula for `symState` as a scalar multiple of `symProj`. -/
theorem symState_eq_smul_symProj [Fintype ι] [DecidableEq ι] (n : ℕ) :
    symState ι n = ((symDim (Fintype.card ι) n : ℂ)⁻¹) • symProj ι n := by
  rfl

/-- Entrywise formula for `symState ι n`. -/
theorem symState_apply [Fintype ι] [DecidableEq ι] (n : ℕ) (x y : Fin n → ι) :
    symState ι n x y = ((symDim (Fintype.card ι) n : ℂ)⁻¹) * symProj ι n x y := by
  rw [symState, Matrix.smul_apply, smul_eq_mul]

/-- `σ^(n)` is positive semidefinite. -/
theorem posSemidef_symState [Fintype ι] [DecidableEq ι] (n : ℕ) :
    (symState ι n).PosSemidef := by
  have hc : (0 : ℝ) ≤ (symDim (Fintype.card ι) n : ℝ)⁻¹ :=
    inv_nonneg.mpr (Nat.cast_nonneg _)
  have heq : symState ι n = (((symDim (Fintype.card ι) n : ℝ)⁻¹ : ℝ) : ℂ) • symProj ι n := by
    simp [symState]
  rw [heq]
  exact posSemidef_ofReal_smul hc (posSemidef_symProj n)

/-- `σ^(n)` is Hermitian. -/
theorem isHermitian_symState [Fintype ι] [DecidableEq ι] (n : ℕ) :
    (symState ι n).IsHermitian :=
  (posSemidef_symState n).isHermitian

/-- `σ^(n)` has trace `1` whenever `ι` is nonempty. -/
theorem trace_symState [Fintype ι] [DecidableEq ι] [Nonempty ι] (n : ℕ) :
    (symState ι n).trace = 1 := by
  have hpos : 0 < symDim (Fintype.card ι) n :=
    symDim_pos (Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero) n
  have hne : (symDim (Fintype.card ι) n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  rw [symState, trace_smul, smul_eq_mul, trace_symProj, inv_mul_cancel₀ hne]

/-- `σ^(n)` is a valid density matrix whenever `ι` is nonempty. -/
theorem isDensityMatrix_symState [Fintype ι] [DecidableEq ι] [Nonempty ι] (n : ℕ) :
    IsDensityMatrix (symState ι n) :=
  ⟨posSemidef_symState n, trace_symState n⟩

/-- `σ^(0) = 1`. -/
@[simp]
theorem symState_zero [Fintype ι] [DecidableEq ι] : symState ι 0 = 1 := by
  simp [symState]

/-- `σ^(1) = τ_d^{⊗ 1}` (`main.tex` line 300). -/
theorem symState_one_eq_tensorPower_maxMixed [Fintype ι] [DecidableEq ι] :
    symState ι 1 = tensorPower 1 (maxMixed ι) := by
  ext x y
  rw [symState, Matrix.smul_apply, symProj_one, Matrix.one_apply, smul_eq_mul,
    tensorPower_apply, Fin.prod_univ_one, maxMixed_apply, symDim_one]
  have hiff : x = y ↔ x 0 = y 0 := by
    constructor
    · intro h; rw [h]
    · intro h; funext i; fin_cases i; exact h
  by_cases h : x = y
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h), mul_one]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h), mul_zero]

/-- `σ^(n)` is invariant under conjugation by any permutation operator. -/
theorem conj_permOp_symState [Fintype ι] [DecidableEq ι] (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permOp ι n σ * symState ι n * (permOp ι n σ)ᴴ = symState ι n := by
  rw [symState, Matrix.mul_smul, Matrix.smul_mul, conj_permOp_symProj]

/-! ### Maximally entangled projectors `ψ_{i,j}` and partial transpose of SWAP -/

/-- The projector `ψ_{i,j}` onto the maximally entangled state between sites `i` and `j`,
tensored with identity on all other sites (`main.tex` Eq. (200), Eq. (291)). -/
noncomputable def maxEntangledProj (ι : Type*) [Fintype ι] [DecidableEq ι]
    {n : ℕ} (i j : Fin n) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  Matrix.of fun x y =>
    if x i = x j ∧ y i = y j ∧ ∀ k, k ≠ i → k ≠ j → x k = y k then
      (Fintype.card ι : ℂ)⁻¹
    else 0

@[simp]
theorem maxEntangledProj_apply [Fintype ι] [DecidableEq ι] {n : ℕ} (i j : Fin n)
    (x y : Fin n → ι) :
    maxEntangledProj ι i j x y =
      if x i = x j ∧ y i = y j ∧ ∀ k, k ≠ i → k ≠ j → x k = y k then
        (Fintype.card ι : ℂ)⁻¹
      else 0 := by
  rfl

/-- `ψ_{i,j}` is Hermitian. -/
theorem isHermitian_maxEntangledProj [Fintype ι] [DecidableEq ι] {n : ℕ} (i j : Fin n) :
    (maxEntangledProj ι i j).IsHermitian := by
  ext x y
  rw [Matrix.conjTranspose_apply, maxEntangledProj_apply, maxEntangledProj_apply]
  have hiff :
      (y i = y j ∧ x i = x j ∧ ∀ k, k ≠ i → k ≠ j → y k = x k) ↔
      (x i = x j ∧ y i = y j ∧ ∀ k, k ≠ i → k ≠ j → x k = y k) := by
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, fun k hki hkj => (h3 k hki hkj).symm⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, fun k hki hkj => (h3 k hki hkj).symm⟩
  by_cases h : y i = y j ∧ x i = x j ∧ ∀ k, k ≠ i → k ≠ j → y k = x k
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h), star_inv₀, Complex.star_def, Complex.conj_natCast]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h), star_zero]

/-- `ψ_{i,j}` is idempotent for `i ≠ j` and nonempty `ι`. -/
theorem maxEntangledProj_mul_self [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ℕ}
    {i j : Fin n} (hij : i ≠ j) :
    maxEntangledProj ι i j * maxEntangledProj ι i j = maxEntangledProj ι i j := by
  ext x y
  rw [Matrix.mul_apply, maxEntangledProj_apply]
  simp_rw [maxEntangledProj_apply]
  have hd : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases hxy : x i = x j ∧ y i = y j ∧ ∀ k, k ≠ i → k ≠ j → x k = y k
  · rw [ite_eq_left hxy]
    obtain ⟨hx, hy, hrest⟩ := hxy
    let g : ι → (Fin n → ι) := fun a k => if k = i ∨ k = j then a else x k
    have hg_inj : Function.Injective g := by
      intro a b hab
      have hi := congrFun hab i
      simpa [g] using hi
    have hsupport : ∀ z : Fin n → ι,
        ((if x i = x j ∧ z i = z j ∧ ∀ k, k ≠ i → k ≠ j → x k = z k then
            (Fintype.card ι : ℂ)⁻¹ else 0) *
          (if z i = z j ∧ y i = y j ∧ ∀ k, k ≠ i → k ≠ j → z k = y k then
            (Fintype.card ι : ℂ)⁻¹ else 0)) =
        if z ∈ Finset.univ.image g then
          (Fintype.card ι : ℂ)⁻¹ * (Fintype.card ι : ℂ)⁻¹
        else 0 := by
      intro z
      have hmem : (z i = z j ∧ ∀ k, k ≠ i → k ≠ j → x k = z k) ↔ z ∈ Finset.univ.image g := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hzij, hzrest⟩
          refine ⟨z i, funext fun k => ?_⟩
          by_cases hki : k = i
          · subst hki; simp [g]
          · by_cases hkj : k = j
            · subst hkj; simp [g, hzij]
            · simp [g, hki, hkj, hzrest k hki hkj]
        · rintro ⟨a, rfl⟩
          refine ⟨by simp [g], fun k hki hkj => by simp [g, hki, hkj]⟩
      by_cases hz : z ∈ Finset.univ.image g
      · obtain ⟨hzij, hzrest⟩ := hmem.mpr hz
        have h1 : x i = x j ∧ z i = z j ∧ ∀ k, k ≠ i → k ≠ j → x k = z k := ⟨hx, hzij, hzrest⟩
        have h2 : z i = z j ∧ y i = y j ∧ ∀ k, k ≠ i → k ≠ j → z k = y k :=
          ⟨hzij, hy, fun k hki hkj => (hzrest k hki hkj).symm.trans (hrest k hki hkj)⟩
        rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hz]
      · have hnot : ¬ (x i = x j ∧ z i = z j ∧ ∀ k, k ≠ i → k ≠ j → x k = z k) := by
          rintro ⟨_, hzij, hzrest⟩
          exact hz (hmem.mp ⟨hzij, hzrest⟩)
        rw [ite_eq_right hnot, zero_mul, ite_eq_right hz]
    simp_rw [hsupport]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.card_image_of_injective _
      hg_inj, Finset.card_univ, nsmul_eq_mul]
    field_simp [hd]
  · rw [ite_eq_right hxy]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : x i = x j ∧ z i = z j ∧ ∀ k, k ≠ i → k ≠ j → x k = z k
    · have h2 : ¬ (z i = z j ∧ y i = y j ∧ ∀ k, k ≠ i → k ≠ j → z k = y k) := by
        rintro ⟨_, hy, hzy⟩
        exact hxy ⟨h1.1, hy, fun k hki hkj => (h1.2.2 k hki hkj).trans (hzy k hki hkj)⟩
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- `ψ_{i,j}` is positive semidefinite for `i ≠ j`. -/
theorem posSemidef_maxEntangledProj [Fintype ι] [DecidableEq ι] {n : ℕ}
    {i j : Fin n} (hij : i ≠ j) : (maxEntangledProj ι i j).PosSemidef := by
  by_cases hne : Nonempty ι
  · have heq : maxEntangledProj ι i j = (maxEntangledProj ι i j)ᴴ * maxEntangledProj ι i j := by
      rw [(isHermitian_maxEntangledProj i j).eq, maxEntangledProj_mul_self hij]
    rw [heq]
    exact posSemidef_conjTranspose_mul_self _
  · have hzero : maxEntangledProj ι i j = 0 := by
      ext x y
      exact absurd ⟨x i⟩ hne
    rw [hzero]
    exact Matrix.PosSemidef.zero

/-- **Partial transpose of SWAP** (`main.tex` Eq. (200), Eq. (291)):
`P_d((i, j))^{Γ_{j}} = d • ψ_{i,j}` for `i ≠ j`. -/
theorem partialTranspose_permOp_swap [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ℕ}
    {i j : Fin n} (hij : i ≠ j) :
    partialTranspose {j} (permOp ι n (Equiv.swap i j)) =
      (Fintype.card ι : ℂ) • maxEntangledProj ι i j := by
  have hd : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext x y
  rw [partialTranspose_apply, permOp_apply, Matrix.smul_apply, maxEntangledProj_apply, smul_eq_mul]
  have hiff :
      swapOn {j} x y ∘ ⇑(Equiv.swap i j) = swapOn {j} y x ↔
      (x i = x j ∧ y i = y j ∧ ∀ k, k ≠ i → k ≠ j → x k = y k) := by
    constructor
    · intro h
      refine ⟨?_, ?_, fun k hki hkj => ?_⟩
      · have hj := congrFun h j
        simpa only [Function.comp_apply, Equiv.swap_apply_right, swapOn_apply,
          Finset.mem_singleton, ↓reduceIte, ite_eq_right hij] using hj
      · have hi := congrFun h i
        simpa only [Function.comp_apply, Equiv.swap_apply_left, swapOn_apply,
          Finset.mem_singleton, ↓reduceIte, ite_eq_right hij] using hi.symm
      · have hk := congrFun h k
        simpa only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hki hkj, swapOn_apply,
          Finset.mem_singleton, ite_eq_right hkj] using hk
    · rintro ⟨hx, hy, hrest⟩
      funext k
      by_cases hki : k = i
      · subst hki
        simp only [Function.comp_apply, Equiv.swap_apply_left, swapOn_apply,
          Finset.mem_singleton, ↓reduceIte, ite_eq_right hij, hy]
      · by_cases hkj : k = j
        · subst hkj
          simp only [Function.comp_apply, Equiv.swap_apply_right, swapOn_apply,
            Finset.mem_singleton, ↓reduceIte, ite_eq_right hij, hx]
        · simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hki hkj, swapOn_apply,
            Finset.mem_singleton, ite_eq_right hkj]
          exact hrest k hki hkj
  by_cases h : swapOn {j} x y ∘ ⇑(Equiv.swap i j) = swapOn {j} y x
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h), mul_inv_cancel₀ hd]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h), mul_zero]

/-- Partial transposition of the last site commutes with left multiplication by `B ⊗ 1`. -/
theorem partialTranspose_last_tensorWithTail_one_mul [Fintype ι] [DecidableEq ι] {m : ℕ}
    (B : Matrix (Fin m → ι) (Fin m → ι) ℂ)
    (X : Matrix (Fin (m + 1) → ι) (Fin (m + 1) → ι) ℂ) :
    partialTranspose {Fin.last m} (tensorWithTail (Nat.le_succ m) B 1 * X) =
      tensorWithTail (Nat.le_succ m) B 1 * partialTranspose {Fin.last m} X := by
  ext x y
  rw [partialTranspose_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp_rw [tensorWithTail_apply, filter_ge_eq_singleton_last, Finset.prod_singleton,
    Matrix.one_apply, partialTranspose_apply]
  let eFun : (Fin (m + 1) → ι) → (Fin (m + 1) → ι) := fun z k =>
    if k = Fin.last m then
      if z k = x (Fin.last m) then y (Fin.last m)
      else if z k = y (Fin.last m) then x (Fin.last m)
      else z k
    else z k
  have heFun_invol : Function.Involutive eFun := fun z => by
    funext k
    by_cases hk : k = Fin.last m
    · subst hk
      by_cases h1 : z (Fin.last m) = x (Fin.last m)
      · by_cases h2 : y (Fin.last m) = x (Fin.last m)
        · simp [eFun, h1, h2]
        · simp [eFun, h1, h2]
      · by_cases h2 : z (Fin.last m) = y (Fin.last m)
        · simp [eFun, h2]
        · simp [eFun, h1, h2]
    · simp [eFun, hk]
  let e : (Fin (m + 1) → ι) ≃ (Fin (m + 1) → ι) := heFun_invol.toPerm
  have hcast : ∀ k : Fin m,
      swapOn {Fin.last m} x y (Fin.castLE (Nat.le_succ m) k) = x (Fin.castLE (Nat.le_succ m) k) :=
    fun k => by
      have hne : Fin.castLE (Nat.le_succ m) k ≠ Fin.last m := Fin.castSucc_ne_last k
      simp [swapOn_apply, hne]
  have hecast : ∀ z (k : Fin m),
      e z (Fin.castLE (Nat.le_succ m) k) = z (Fin.castLE (Nat.le_succ m) k) :=
    fun z k => by
      have hne : Fin.castLE (Nat.le_succ m) k ≠ Fin.last m := Fin.castSucc_ne_last k
      simp [e, eFun, hne]
  have hsum :
      (∑ z : Fin (m + 1) → ι,
        B (fun i => x (Fin.castLE (Nat.le_succ m) i))
          (fun i => z (Fin.castLE (Nat.le_succ m) i)) *
          (if x (Fin.last m) = z (Fin.last m) then (1 : ℂ) else 0) *
          X (swapOn {Fin.last m} z y) (swapOn {Fin.last m} y z)) =
      ∑ z : Fin (m + 1) → ι,
        B (fun i => swapOn {Fin.last m} x y (Fin.castLE (Nat.le_succ m) i))
          (fun i => z (Fin.castLE (Nat.le_succ m) i)) *
          (if swapOn {Fin.last m} x y (Fin.last m) = z (Fin.last m) then (1 : ℂ) else 0) *
          X z (swapOn {Fin.last m} y x) := by
    refine Fintype.sum_equiv e _ _ fun z => ?_
    simp_rw [hcast, hecast]
    have hsw_last : swapOn {Fin.last m} x y (Fin.last m) = y (Fin.last m) := by
      simp [swapOn_apply]
    rw [hsw_last]
    by_cases hz : z (Fin.last m) = x (Fin.last m)
    · have hez : e z (Fin.last m) = y (Fin.last m) := by
        change eFun z (Fin.last m) = y (Fin.last m)
        simp [eFun, hz]
      have hsw : swapOn {Fin.last m} z y = e z := by
        funext k
        by_cases hk : k = Fin.last m
        · subst hk; simp [swapOn_apply, hez]
        · change swapOn {Fin.last m} z y k = eFun z k
          simp [swapOn_apply, eFun, hk]
      have hsw2 : swapOn {Fin.last m} y z = swapOn {Fin.last m} y x := by
        funext k
        by_cases hk : k = Fin.last m
        · subst hk; simp [swapOn_apply, hz]
        · simp [swapOn_apply, hk]
      rw [hz, hez, hsw, hsw2]
      simp only [↓reduceIte]
    · have hne : y (Fin.last m) ≠ e z (Fin.last m) := by
        change y (Fin.last m) ≠ eFun z (Fin.last m)
        by_cases hz2 : z (Fin.last m) = y (Fin.last m)
        · simp only [eFun, ↓reduceIte, ite_eq_right hz, ite_eq_left hz2]
          intro heq
          exact hz (hz2.trans heq)
        · simp only [eFun, ↓reduceIte, ite_eq_right hz, ite_eq_right hz2]
          exact Ne.symm hz2
      have hne' : x (Fin.last m) ≠ z (Fin.last m) := Ne.symm hz
      simp only [ite_eq_right hne, ite_eq_right hne', mul_zero, zero_mul]
  exact hsum.symm

/-- The operator `A_{m+1} := Π_m ⊗ 1` on `m + 1` copies (`main.tex` Eq. (333), Eq. (440)). -/
noncomputable def symPrefixOp (ι : Type*) [DecidableEq ι] (m : ℕ) :
    Matrix (Fin (m + 1) → ι) (Fin (m + 1) → ι) ℂ :=
  tensorWithTail (Nat.le_succ m) (symProj ι m) 1

/-- The operator `Ψ_{m+1} := ∑_{i < m} ψ_{i, m}` on `m + 1` copies (`main.tex` Eq. (333),
Eq. (440)). -/
noncomputable def maxEntangledSum (ι : Type*) [Fintype ι] [DecidableEq ι] (m : ℕ) :
    Matrix (Fin (m + 1) → ι) (Fin (m + 1) → ι) ℂ :=
  ∑ i : Fin m, maxEntangledProj ι (Fin.castSucc i) (Fin.last m)

/-- Formula for the last-leg partial transpose of `Π_{m+1}` (`main.tex` Eq. (336), Eq. (443)):
`Π_{m+1}^{Γ_{m+1}} = (1 / (m + 1)) • A_{m+1} * (1 + d • Ψ_{m+1})`. -/
theorem partialTranspose_last_symProj [Fintype ι] [DecidableEq ι] [Nonempty ι] (m : ℕ) :
    partialTranspose {Fin.last m} (symProj ι (m + 1)) =
      ((m + 1 : ℂ)⁻¹) •
        (symPrefixOp ι m * (1 + (Fintype.card ι : ℂ) • maxEntangledSum ι m)) := by
  rw [symProj_succ, partialTranspose_smul, partialTranspose_last_tensorWithTail_one_mul,
    partialTranspose_add, partialTranspose_one, partialTranspose_sum]
  congr 2
  rw [maxEntangledSum, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact partialTranspose_permOp_swap (Fin.castSucc_ne_last i)

/-- Conjugation by `P_d(embedPermLast π')` maps `ψ_{i, m}` to `ψ_{π'(i), m}` (`main.tex`
line 445). -/
private theorem conj_embedPermLast_maxEntangledProj [Fintype ι] [DecidableEq ι] {m : ℕ}
    (π' : Equiv.Perm (Fin m)) (i : Fin m) :
    permOp ι (m + 1) (embedPermLast π') *
      maxEntangledProj ι (Fin.castSucc i) (Fin.last m) *
      (permOp ι (m + 1) (embedPermLast π'))ᴴ =
      maxEntangledProj ι (Fin.castSucc (π' i)) (Fin.last m) := by
  ext x y
  rw [conj_permOp_apply, maxEntangledProj_apply, maxEntangledProj_apply]
  have h1 : (x ∘ embedPermLast π') (Fin.castSucc i) = x (Fin.castSucc (π' i)) := by simp
  have h2 : (x ∘ embedPermLast π') (Fin.last m) = x (Fin.last m) := by simp
  have h3 : (y ∘ embedPermLast π') (Fin.castSucc i) = y (Fin.castSucc (π' i)) := by simp
  have h4 : (y ∘ embedPermLast π') (Fin.last m) = y (Fin.last m) := by simp
  have hiff :
      (∀ k : Fin (m + 1), k ≠ Fin.castSucc i → k ≠ Fin.last m →
        (x ∘ embedPermLast π') k = (y ∘ embedPermLast π') k) ↔
      (∀ l : Fin (m + 1), l ≠ Fin.castSucc (π' i) → l ≠ Fin.last m → x l = y l) := by
    constructor
    · intro h l hl1 hl2
      have hk := h ((embedPermLast π').symm l)
      have hne1 : (embedPermLast π').symm l ≠ Fin.castSucc i := by
        intro heq
        apply hl1
        have := congrArg (embedPermLast π') heq
        simpa using this
      have hne2 : (embedPermLast π').symm l ≠ Fin.last m := by
        intro heq
        apply hl2
        have := congrArg (embedPermLast π') heq
        simpa using this
      simpa using hk hne1 hne2
    · intro h k hk1 hk2
      apply h (embedPermLast π' k)
      · intro heq
        apply hk1
        exact (embedPermLast π').injective (by simpa using heq)
      · intro heq
        apply hk2
        exact (embedPermLast π').injective (by simpa using heq)
  rw [h1, h2, h3, h4]
  by_cases hcond : x (Fin.castSucc (π' i)) = x (Fin.last m) ∧
      y (Fin.castSucc (π' i)) = y (Fin.last m) ∧
      ∀ l : Fin (m + 1), l ≠ Fin.castSucc (π' i) → l ≠ Fin.last m → x l = y l
  · rw [ite_eq_left ⟨hcond.1, hcond.2.1, hiff.mpr hcond.2.2⟩, ite_eq_left hcond]
  · have hcond' : ¬ (x (Fin.castSucc (π' i)) = x (Fin.last m) ∧
        y (Fin.castSucc (π' i)) = y (Fin.last m) ∧
        ∀ k : Fin (m + 1), k ≠ Fin.castSucc i → k ≠ Fin.last m →
          (x ∘ embedPermLast π') k = (y ∘ embedPermLast π') k) := by
      rintro ⟨a, b, c⟩
      exact hcond ⟨a, b, hiff.mp c⟩
    rw [ite_eq_right hcond', ite_eq_right hcond]

/-- `A_{m+1}` and `Ψ_{m+1}` commute (`main.tex` line 338, lines 445–448). -/
theorem symPrefixOp_commute_maxEntangledSum [Fintype ι] [DecidableEq ι] (m : ℕ) :
    symPrefixOp ι m * maxEntangledSum ι m = maxEntangledSum ι m * symPrefixOp ι m := by
  have hperm_comm : ∀ π' : Equiv.Perm (Fin m),
      permOp ι (m + 1) (embedPermLast π') * maxEntangledSum ι m =
        maxEntangledSum ι m * permOp ι (m + 1) (embedPermLast π') := by
    intro π'
    have hU : (permOp ι (m + 1) (embedPermLast π'))ᴴ * permOp ι (m + 1) (embedPermLast π') = 1 :=
      (mem_unitaryGroup_iff').mp (permOp_mem_unitaryGroup (m + 1) (embedPermLast π'))
    have hconj : permOp ι (m + 1) (embedPermLast π') * maxEntangledSum ι m *
        (permOp ι (m + 1) (embedPermLast π'))ᴴ = maxEntangledSum ι m := by
      simp only [maxEntangledSum, Finset.mul_sum, Finset.sum_mul]
      simp_rw [conj_embedPermLast_maxEntangledProj]
      exact Fintype.sum_equiv π' _ _ fun _ => rfl
    calc
      permOp ι (m + 1) (embedPermLast π') * maxEntangledSum ι m
          = permOp ι (m + 1) (embedPermLast π') * maxEntangledSum ι m *
              ((permOp ι (m + 1) (embedPermLast π'))ᴴ * permOp ι (m + 1) (embedPermLast π')) := by
                rw [hU, Matrix.mul_one]
      _ = (permOp ι (m + 1) (embedPermLast π') * maxEntangledSum ι m *
            (permOp ι (m + 1) (embedPermLast π'))ᴴ) * permOp ι (m + 1) (embedPermLast π') := by
              simp only [Matrix.mul_assoc]
      _ = maxEntangledSum ι m * permOp ι (m + 1) (embedPermLast π') := by rw [hconj]
  have hA_eq : symPrefixOp ι m =
      ((Nat.factorial m : ℂ)⁻¹) •
        ∑ π' : Equiv.Perm (Fin m), permOp ι (m + 1) (embedPermLast π') := by
    rw [symPrefixOp, symProj, tensorWithTail_smul, tensorWithTail_sum]
    simp_rw [← permOp_embedPermLast]
  rw [hA_eq, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun π' _ => hperm_comm π'

/-- `A_{m+1}` is positive semidefinite. -/
theorem posSemidef_symPrefixOp [Finite ι] [DecidableEq ι] (m : ℕ) :
    (symPrefixOp ι m).PosSemidef :=
  posSemidef_tensorWithTail (Nat.le_succ m) (posSemidef_symProj m) Matrix.PosSemidef.one

/-- `Ψ_{m+1}` is positive semidefinite. -/
theorem posSemidef_maxEntangledSum [Fintype ι] [DecidableEq ι] (m : ℕ) :
    (maxEntangledSum ι m).PosSemidef :=
  Matrix.posSemidef_sum _ fun i _ => posSemidef_maxEntangledProj (Fin.castSucc_ne_last i)

/-- `A_{m+1} * Ψ_{m+1}` is positive semidefinite (`main.tex` line 338, 448). -/
theorem posSemidef_symPrefixOp_mul_maxEntangledSum [Fintype ι] [DecidableEq ι] (m : ℕ) :
    (symPrefixOp ι m * maxEntangledSum ι m).PosSemidef :=
  posSemidef_mul_of_commute (posSemidef_symPrefixOp m) (posSemidef_maxEntangledSum m)
    (symPrefixOp_commute_maxEntangledSum m)

/-- The last-leg partial transpose of `Π_{m+1}` is positive semidefinite (`main.tex` line 620). -/
theorem posSemidef_partialTranspose_last_symProj [Finite ι] [DecidableEq ι] [Nonempty ι]
    (m : ℕ) : (partialTranspose {Fin.last m} (symProj ι (m + 1))).PosSemidef := by
  have := Fintype.ofFinite ι
  rw [partialTranspose_last_symProj, mul_add, Matrix.mul_one, Matrix.mul_smul]
  have h1 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have h2 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  have hinner : (symPrefixOp ι m +
      (Fintype.card ι : ℂ) • (symPrefixOp ι m * maxEntangledSum ι m)).PosSemidef :=
    (posSemidef_symPrefixOp m).add
      (posSemidef_ofReal_smul h2 (posSemidef_symPrefixOp_mul_maxEntangledSum m))
  have heq : ((m + 1 : ℂ)⁻¹) = ((((m + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [heq]
  exact posSemidef_ofReal_smul h1 hinner

/-- The last-leg partial transpose of `σ^(m+1)` is positive semidefinite (`main.tex` line 620). -/
theorem posSemidef_partialTranspose_last_symState [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (m : ℕ) : (partialTranspose {Fin.last m} (symState ι (m + 1))).PosSemidef := by
  rw [symState, partialTranspose_smul]
  have hc : (0 : ℝ) ≤ (symDim (Fintype.card ι) (m + 1) : ℝ)⁻¹ :=
    inv_nonneg.mpr (Nat.cast_nonneg _)
  have heq : ((symDim (Fintype.card ι) (m + 1) : ℂ)⁻¹) =
      (((symDim (Fintype.card ι) (m + 1) : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [heq]
  exact posSemidef_ofReal_smul hc (posSemidef_partialTranspose_last_symProj m)

/-- `‖(σ^(m+1))^{Γ_{m+1}}‖₁ = 1` (`main.tex` line 620). -/
theorem traceNorm_partialTranspose_last_symState [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (m : ℕ) : (partialTranspose {Fin.last m} (symState ι (m + 1))).traceNorm = 1 := by
  rw [traceNorm_eq_trace_re_of_posSemidef (posSemidef_partialTranspose_last_symState m),
    trace_partialTranspose, trace_symState]
  simp

/-- `‖A_{m+1}‖₁ = d * D_m` (`main.tex` line 338, Eq. (449)). -/
theorem traceNorm_symPrefixOp [Fintype ι] [DecidableEq ι] (m : ℕ) :
    (symPrefixOp ι m).traceNorm = (Fintype.card ι : ℝ) * (symDim (Fintype.card ι) m : ℝ) := by
  have hsub : m + 1 - m = 1 := by omega
  rw [traceNorm_eq_trace_re_of_posSemidef (posSemidef_symPrefixOp m), symPrefixOp,
    trace_tensorWithTail, trace_symProj, trace_one, hsub, pow_one]
  norm_cast
  ring

/-- `tr(A_{m+1} * Ψ_{m+1}) = m * D_m / d` (`main.tex` line 338, Eq. (449)). -/
theorem trace_symPrefixOp_mul_maxEntangledSum [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (m : ℕ) :
    (symPrefixOp ι m * maxEntangledSum ι m).trace =
      (m : ℂ) * (symDim (Fintype.card ι) m : ℂ) / (Fintype.card ι : ℂ) := by
  have hd : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hterm : ∀ i : Fin m,
      (symPrefixOp ι m * maxEntangledProj ι (Fin.castSucc i) (Fin.last m)).trace =
        (symDim (Fintype.card ι) m : ℂ) / (Fintype.card ι : ℂ) := by
    intro i
    have hptA : partialTranspose {Fin.last m} (symPrefixOp ι m) = symPrefixOp ι m := by
      calc
        partialTranspose {Fin.last m} (symPrefixOp ι m)
            = partialTranspose {Fin.last m} (symPrefixOp ι m * 1) := by rw [Matrix.mul_one]
        _ = symPrefixOp ι m * partialTranspose {Fin.last m} 1 :=
              partialTranspose_last_tensorWithTail_one_mul _ _
        _ = symPrefixOp ι m := by rw [partialTranspose_one, Matrix.mul_one]
    have hswap := partialTranspose_permOp_swap (ι := ι) (Fin.castSucc_ne_last i)
    have hmul : (Fintype.card ι : ℂ) *
        (symPrefixOp ι m * maxEntangledProj ι (Fin.castSucc i) (Fin.last m)).trace =
        (symDim (Fintype.card ι) m : ℂ) := by
      calc
        (Fintype.card ι : ℂ) *
            (symPrefixOp ι m * maxEntangledProj ι (Fin.castSucc i) (Fin.last m)).trace
            = (symPrefixOp ι m * ((Fintype.card ι : ℂ) •
                maxEntangledProj ι (Fin.castSucc i) (Fin.last m))).trace := by
                  rw [Matrix.mul_smul, trace_smul, smul_eq_mul]
        _ = (partialTranspose {Fin.last m} (symPrefixOp ι m) *
              partialTranspose {Fin.last m}
                (permOp ι (m + 1) (Equiv.swap (Fin.castSucc i) (Fin.last m)))).trace := by
                  rw [hptA, hswap]
        _ = (symPrefixOp ι m *
              permOp ι (m + 1) (Equiv.swap (Fin.castSucc i) (Fin.last m))).trace :=
              trace_partialTranspose_mul _ _ _
        _ = (symProj ι m).trace := trace_tensorWithTail_one_mul_permOp_swap _ i
        _ = (symDim (Fintype.card ι) m : ℂ) := trace_symProj m
    rw [eq_div_iff hd, mul_comm]
    exact hmul
  rw [maxEntangledSum, Finset.mul_sum, trace_sum]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- `‖A_{m+1} * Ψ_{m+1}‖₁ = m * D_m / d` (`main.tex` line 338, Eq. (449)). -/
theorem traceNorm_symPrefixOp_mul_maxEntangledSum [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (m : ℕ) :
    (symPrefixOp ι m * maxEntangledSum ι m).traceNorm =
      (m : ℝ) * (symDim (Fintype.card ι) m : ℝ) / (Fintype.card ι : ℝ) := by
  rw [traceNorm_eq_trace_re_of_posSemidef (posSemidef_symPrefixOp_mul_maxEntangledSum m),
    trace_symPrefixOp_mul_maxEntangledSum]
  have heq : (m : ℂ) * (symDim (Fintype.card ι) m : ℂ) / (Fintype.card ι : ℂ) =
      (((m : ℝ) * (symDim (Fintype.card ι) m : ℝ) / (Fintype.card ι : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [heq, Complex.ofReal_re]

/-! ### Single-depolarization operator and Lemma 2 -/

/-- The **single-depolarization operator** `D_{m+1}(σ^(m+1)) = σ^(m+1) - σ^(m) ⊗ τ_d` on
`m + 1` copies (`main.tex` line 306, line 411). -/
noncomputable def singleDepolarize (ι : Type*) [Fintype ι] [DecidableEq ι] (m : ℕ) :
    Matrix (Fin (m + 1) → ι) (Fin (m + 1) → ι) ℂ :=
  symState ι (m + 1) - tensorWithTail (Nat.le_succ m) (symState ι m) (maxMixed ι)

/-- Unfolding formula for `singleDepolarize`. -/
theorem singleDepolarize_eq [Fintype ι] [DecidableEq ι] (m : ℕ) :
    singleDepolarize ι m =
      symState ι (m + 1) - tensorWithTail (Nat.le_succ m) (symState ι m) (maxMixed ι) := by
  rfl

/-- `singleDepolarize ι m` is Hermitian. -/
theorem isHermitian_singleDepolarize [Fintype ι] [DecidableEq ι] (m : ℕ) :
    (singleDepolarize ι m).IsHermitian :=
  (isHermitian_symState (m + 1)).sub
    (isHermitian_tensorWithTail (Nat.le_succ m) (isHermitian_symState m) isHermitian_maxMixed)

/-- `singleDepolarize ι m` is traceless (`main.tex` line 306). -/
theorem trace_singleDepolarize [Fintype ι] [DecidableEq ι] [Nonempty ι] (m : ℕ) :
    (singleDepolarize ι m).trace = 0 := by
  rw [singleDepolarize, trace_sub, trace_symState, trace_tensorWithTail, trace_symState,
    trace_maxMixed, one_pow, mul_one, sub_self]

/-- **Lemma 2 (`lem:last-leg-depolarize-trace-norm-bound`, `main.tex` lines 318–322, 427–458)**:
For `m + 1` copies of a `d`-dimensional system (`d = Fintype.card ι ≥ 1`),
`(1 / 2) ‖D_{m+1}(σ^(m+1))^{Γ_{m+1}}‖₁ ≤ m / (d + m)`. -/
theorem half_traceNorm_partialTranspose_singleDepolarize_le [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (m : ℕ) :
    (1 / 2 : ℝ) * (partialTranspose {Fin.last m} (singleDepolarize ι m)).traceNorm ≤
      (m : ℝ) / ((Fintype.card ι : ℝ) + m) := by
  set d : ℝ := (Fintype.card ι : ℝ)
  set D0 : ℝ := (symDim (Fintype.card ι) m : ℝ)
  set D1 : ℝ := (symDim (Fintype.card ι) (m + 1) : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have hD0_pos : 0 < D0 := Nat.cast_pos.mpr
    (symDim_pos (Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero) m)
  have hD1_pos : 0 < D1 := Nat.cast_pos.mpr
    (symDim_pos (Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero) (m + 1))
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hdm_pos : 0 < d + m := by positivity
  have hrec : D1 * ((m : ℝ) + 1) = D0 * (d + m) := by
    have hnat := symDim_succ_mul (Fintype.card ι) m
    have hcast : ((symDim (Fintype.card ι) (m + 1) * (m + 1) : ℕ) : ℝ) =
        ((symDim (Fintype.card ι) m * (Fintype.card ι + m) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast
    exact hcast
  have htail_eq :
      tensorWithTail (Nat.le_succ m) (symState ι m) (maxMixed ι) =
        (((d * D0)⁻¹ : ℝ) : ℂ) • symPrefixOp ι m := by
    ext x y
    simp only [tensorWithTail_apply, symState, symPrefixOp, Matrix.smul_apply, smul_eq_mul,
      filter_ge_eq_singleton_last, Finset.prod_singleton, maxMixed_apply, Matrix.one_apply]
    push_cast [d, D0]
    by_cases hlast : x (Fin.last m) = y (Fin.last m)
    · rw [ite_eq_left hlast, ite_eq_left hlast, mul_one, mul_inv]
      ring
    · rw [ite_eq_right hlast, ite_eq_right hlast, mul_zero, mul_zero, mul_zero]
  have hpt_A : partialTranspose {Fin.last m} (symPrefixOp ι m) = symPrefixOp ι m := by
    calc
      partialTranspose {Fin.last m} (symPrefixOp ι m)
          = partialTranspose {Fin.last m} (symPrefixOp ι m * 1) := by rw [Matrix.mul_one]
      _ = symPrefixOp ι m * partialTranspose {Fin.last m} 1 :=
            partialTranspose_last_tensorWithTail_one_mul _ _
      _ = symPrefixOp ι m := by rw [partialTranspose_one, Matrix.mul_one]
  set c₁ : ℝ := (((m : ℝ) + 1) * D1)⁻¹ - (d * D0)⁻¹
  set c₂ : ℝ := d / (((m : ℝ) + 1) * D1)
  have hdecomp :
      partialTranspose {Fin.last m} (singleDepolarize ι m) =
        (c₁ : ℂ) • symPrefixOp ι m +
          (c₂ : ℂ) • (symPrefixOp ι m * maxEntangledSum ι m) := by
    rw [singleDepolarize, partialTranspose_sub, htail_eq, partialTranspose_smul, hpt_A,
      symState, partialTranspose_smul, partialTranspose_last_symProj, mul_add, Matrix.mul_one,
      Matrix.mul_smul, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    have hcoeff1 : (symDim (Fintype.card ι) (m + 1) : ℂ)⁻¹ * ((m + 1 : ℂ)⁻¹) -
        (((d * D0)⁻¹ : ℝ) : ℂ) = (c₁ : ℂ) := by
      simp only [c₁, d, D0, D1]
      push_cast
      rw [mul_inv, mul_inv]
      ring
    have hcoeff2 : (symDim (Fintype.card ι) (m + 1) : ℂ)⁻¹ *
        ((m + 1 : ℂ)⁻¹ * (Fintype.card ι : ℂ)) = (c₂ : ℂ) := by
      simp only [c₂, d, D1]
      push_cast
      rw [div_eq_mul_inv, mul_inv]
      ring
    rw [sub_eq_add_neg, add_right_comm, ← neg_smul, ← add_smul, ← sub_eq_add_neg, hcoeff1,
      mul_assoc, hcoeff2]
  have htri :
      (partialTranspose {Fin.last m} (singleDepolarize ι m)).traceNorm ≤
        |c₁| * (d * D0) + |c₂| * ((m : ℝ) * D0 / d) := by
    rw [hdecomp]
    calc
      ((c₁ : ℂ) • symPrefixOp ι m +
          (c₂ : ℂ) • (symPrefixOp ι m * maxEntangledSum ι m)).traceNorm
          ≤ ((c₁ : ℂ) • symPrefixOp ι m).traceNorm +
              ((c₂ : ℂ) • (symPrefixOp ι m * maxEntangledSum ι m)).traceNorm :=
            Matrix.traceNorm_add_le _ _
      _ = ‖(c₁ : ℂ)‖ * (symPrefixOp ι m).traceNorm +
            ‖(c₂ : ℂ)‖ * (symPrefixOp ι m * maxEntangledSum ι m).traceNorm := by
            rw [Matrix.traceNorm_smul, Matrix.traceNorm_smul]
      _ = |c₁| * (d * D0) + |c₂| * ((m : ℝ) * D0 / d) := by
            rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
              traceNorm_symPrefixOp, traceNorm_symPrefixOp_mul_maxEntangledSum]
  have hc1_eq : c₁ = -((m : ℝ) / (d * (d + m) * D0)) := by
    have hmul1 : ((m : ℝ) + 1) * D1 = (d + m) * D0 := by linarith [hrec]
    simp only [c₁, hmul1]
    field_simp [hd_pos.ne', hdm_pos.ne', hD0_pos.ne']
    ring
  have hc1_abs : |c₁| = (m : ℝ) / (d * (d + m) * D0) := by
    rw [hc1_eq, abs_neg, abs_of_nonneg (by positivity)]
  have hc2_abs : |c₂| = d / ((d + m) * D0) := by
    have hmul1 : ((m : ℝ) + 1) * D1 = (d + m) * D0 := by linarith [hrec]
    simp only [c₂, hmul1]
    exact abs_of_nonneg (by positivity)
  have hrhs : |c₁| * (d * D0) + |c₂| * ((m : ℝ) * D0 / d) = 2 * ((m : ℝ) / (d + m)) := by
    rw [hc1_abs, hc2_abs]
    field_simp [hd_pos.ne', hdm_pos.ne', hD0_pos.ne']
    ring
  rw [hrhs] at htri
  linarith

/-- **Lemma 2 (`lem:last-leg-depolarize-trace-norm-bound`, 1-indexed form for `m ≥ 1`)**:
`(1 / 2) ‖D_m(σ^(m))^{Γ_m}‖₁ ≤ (m - 1) / (d + m - 1)` for every `m ≥ 1` and nonempty `ι`. -/
theorem lem_last_leg_depolarize_trace_norm_bound [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {m : ℕ} (hm : 1 ≤ m) :
    (1 / 2 : ℝ) *
        (partialTranspose {Fin.last (m - 1)} (singleDepolarize ι (m - 1))).traceNorm ≤
      ((m : ℝ) - 1) / ((Fintype.card ι : ℝ) + m - 1) := by
  have h := half_traceNorm_partialTranspose_singleDepolarize_le (ι := ι) (m - 1)
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hm
  rw [hcast] at h
  simpa [add_sub_assoc] using h

end Papers.arxiv_2608_27217
