module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Gaudreault, "Approximate
   thermodynamics of the two-dimensional Ising model in an external magnetic field",
   arXiv:2607.16735 (v1), https://arxiv.org/abs/2607.16735v1, DOI:
   https://doi.org/10.1088/1751-8121/adcd32. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16735.KaufmanFermions

/-!
# Kaufman Fock Occupation Projectors and Sector Parity Traces

Fock-space mode occupation projectors `fockModeProj`, joint occupation projectors `fockProj`,
configuration parity `fockConfigSign` / `fockConfigParity`, diagonal spectral expansions, and
sector trace product formulas for Mathieu Gaudreault, *Approximate thermodynamics of the
two-dimensional Ising model in an external magnetic field* (`arXiv:2607.16735v1`,
`manuscript_v6.0.tex`, Section III.B).

## Main declarations
`fockModeProj`, `fockProj`, `fockProj_isHermitian`, `fockProj_mul_fockProj`,
`sum_fockProj_eq_one`, `fockProj_trace`, `exists_vec_fockProj_mulVec_eq`,
`fockConfigSign`, `fockConfigParity`, `two_smul_kaufmanNum_sub_one_mul_fockProj`,
`spinFlipOp_mul_fockProj`, `sectorProj_mul_fockProj`, `exp_kaufmanNum_mul_fockProj`,
`sectorProj_mul_prod_exp_kaufmanNum`, `trace_sectorProj_mul_prod_exp_kaufmanNum`,
`sum_exp_fockConfigParity_eq`, `trace_sectorProj_mul_prod_exp_kaufmanNum_eq_cosh_sinh`.

## Source correspondence
In `manuscript_v6.0.tex`, Section III.B (`line 289`, following `\label{eq:tranfer_2d_10}`):
Fock-space occupation projectors, spin-flip parity decomposition, and sector traces of diagonal
fermionic exponentials yielding the Kaufman `cosh`/`sinh` product trace formula.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2607_16735

open Complex Matrix
open scoped Matrix BigOperators ComplexConjugate

/-! ### Private list-product and fermionic-flip helpers -/
section Helpers

private lemma list_prod_conjTranspose_of_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : List (Matrix ι ι ℂ)) (hcomm : L.Pairwise Commute) (hherm : ∀ A ∈ L, Aᴴ = A) :
    L.prodᴴ = L.prod := by
  induction L with
  | nil => simp
  | cons A tl ih =>
    rw [List.pairwise_cons] at hcomm
    have hAt : Commute A tl.prod := Commute.list_prod_right _ _ hcomm.1
    have hA : Aᴴ = A := hherm A List.mem_cons_self
    have htl : tl.prodᴴ = tl.prod :=
      ih hcomm.2 (fun B hB ↦ hherm B (List.mem_cons_of_mem A hB))
    rw [List.prod_cons, conjTranspose_mul, hA, htl, ← hAt.eq]

private lemma list_prod_mul_list_prod_of_commute {α M : Type*} [Monoid M]
    (xs : List α) (f g : α → M) (hcomm : ∀ x ∈ xs, ∀ y ∈ xs, Commute (g x) (f y)) :
    (xs.map f).prod * (xs.map g).prod = (xs.map fun x ↦ f x * g x).prod := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have hgx : Commute (g x) (tl.map f).prod := by
      refine Commute.list_prod_right _ _ ?_
      intro m hm
      rcases List.mem_map.mp hm with ⟨y, hy, rfl⟩
      exact hcomm x List.mem_cons_self y (List.mem_cons_of_mem x hy)
    have htl : (tl.map f).prod * (tl.map g).prod = (tl.map fun y ↦ f y * g y).prod :=
      ih fun a ha b hb ↦ hcomm a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb)
    calc
      (f x * (tl.map f).prod) * (g x * (tl.map g).prod)
          = f x * ((tl.map f).prod * g x) * (tl.map g).prod := by simp [mul_assoc]
      _ = f x * (g x * (tl.map f).prod) * (tl.map g).prod := by rw [hgx.eq]
      _ = (f x * g x) * ((tl.map f).prod * (tl.map g).prod) := by simp [mul_assoc]
      _ = (f x * g x) * (tl.map fun y ↦ f y * g y).prod := by rw [htl]

private lemma mul_list_prod_eq_smul_of_mem {α M : Type*} [Monoid M] [MulAction ℂ M]
    [IsScalarTower ℂ M M] [SMulCommClass ℂ M M]
    (xs : List α) (f : α → M) (A : M) (c : ℂ) (x : α) (hx : x ∈ xs)
    (hcomm : ∀ y ∈ xs, Commute A (f y)) (hAx : A * f x = c • f x) :
    A * (xs.map f).prod = c • (xs.map f).prod := by
  induction xs with
  | nil => simp at hx
  | cons y tl ih =>
    simp only [List.map_cons, List.prod_cons, ← mul_assoc]
    rcases List.mem_cons.mp hx with rfl | hxtl
    · rw [hAx, smul_mul_assoc]
    · have hAy : Commute A (f y) := hcomm y List.mem_cons_self
      rw [hAy.eq, mul_assoc, ih hxtl (fun z hz ↦ hcomm z (List.mem_cons_of_mem y hz)),
        mul_smul_comm]

private lemma list_prod_mul_eq_smul {α M : Type*} [Monoid M] [MulAction ℂ M]
    [SMulCommClass ℂ M M]
    (xs : List α) (A : α → M) (c : α → ℂ) (P : M)
    (hact : ∀ x ∈ xs, A x * P = c x • P) :
    (xs.map A).prod * P = (xs.map c).prod • P := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
    simp only [List.map_cons, List.prod_cons, mul_assoc]
    rw [ih (fun y hy ↦ hact y (List.mem_cons_of_mem x hy)), mul_smul_comm,
      hact x List.mem_cons_self, smul_smul, mul_comm (tl.map c).prod (c x)]

private lemma list_prod_ofFn_eq_finset_prod {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin n → M) :
    (List.ofFn f).prod = ∏ r : Fin n, f r := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, ih]

private lemma sum_ofFn_prod_bool {M : Type*} [Semiring M] {m : ℕ} (P : Fin m → Bool → M)
    (hsum : ∀ i : Fin m, P i true + P i false = 1) :
    ∑ b : Fin m → Bool, (List.ofFn fun i : Fin m ↦ P i (b i)).prod = 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    let e : (Fin (k + 1) → Bool) ≃ Bool × (Fin k → Bool) :=
      (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Bool)).symm
    rw [Fintype.sum_equiv e _ (fun p ↦ P 0 p.1 * (List.ofFn fun i : Fin k ↦ P i.succ (p.2 i)).prod)
      (fun b ↦ by simp [e, List.ofFn_succ, Fin.tail])]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ih (fun i a ↦ P i.succ a) (fun i ↦ hsum i.succ), mul_one]
    simp [hsum 0]

private lemma conj_list_prod_of_invol {α M : Type*} [Monoid M]
    (W : M) (hW : W * W = 1) (xs : List α) (f : α → M) :
    W * (xs.map f).prod * W = (xs.map fun x ↦ W * f x * W).prod := by
  induction xs with
  | nil => simp [hW]
  | cons x tl ih =>
    simp only [List.map_cons, List.prod_cons]
    calc
      W * (f x * (tl.map f).prod) * W
          = (W * f x * 1) * ((tl.map f).prod * W) := by simp [mul_assoc]
      _ = (W * f x * (W * W)) * ((tl.map f).prod * W) := by rw [hW]
      _ = (W * f x * W) * (W * (tl.map f).prod * W) := by simp [mul_assoc]
      _ = (W * f x * W) * (tl.map fun y ↦ W * f y * W).prod := by rw [ih]

private noncomputable def kaufmanFlip (n : ℕ) (σ : Bool) (r : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  kaufmanMode n σ r + (kaufmanMode n σ r)ᴴ

private lemma kaufmanFlip_conjTranspose (n : ℕ) (σ : Bool) (r : Fin n) :
    (kaufmanFlip n σ r)ᴴ = kaufmanFlip n σ r := by
  simp only [kaufmanFlip, conjTranspose_add, conjTranspose_conjTranspose, add_comm]

private lemma kaufmanFlip_mul_self (n : ℕ) [NeZero n] (σ : Bool) (r : Fin n) :
    kaufmanFlip n σ r * kaufmanFlip n σ r = 1 := by
  have hcar := kaufmanMode_adjoint_anticommute n σ r r
  simp only [↓reduceIte] at hcar
  simp only [kaufmanFlip, add_mul, mul_add, kaufmanMode_mul_self, kaufmanMode_adjoint_mul_self,
    zero_add, add_comm ((kaufmanMode n σ r) * (kaufmanMode n σ r)ᴴ), hcar]

private lemma kaufmanFlip_conj_kaufmanNum_same (n : ℕ) [NeZero n] (σ : Bool) (r : Fin n) :
    kaufmanFlip n σ r * kaufmanNum n σ r * kaufmanFlip n σ r = 1 - kaufmanNum n σ r := by
  have hcar : kaufmanMode n σ r * (kaufmanMode n σ r)ᴴ = 1 - kaufmanNum n σ r :=
    eq_sub_of_add_eq' <| by
      simpa [kaufmanNum_def] using kaufmanMode_adjoint_anticommute n σ r r
  have hleft : kaufmanFlip n σ r * kaufmanNum n σ r = kaufmanMode n σ r := by
    rw [kaufmanFlip, kaufmanNum_def, add_mul, ← Matrix.mul_assoc, hcar, sub_mul, one_mul,
      kaufmanNum_def, Matrix.mul_assoc, kaufmanMode_mul_self, mul_zero, sub_zero,
      ← Matrix.mul_assoc, kaufmanMode_adjoint_mul_self, zero_mul, add_zero]
  rw [hleft, kaufmanFlip, mul_add, kaufmanMode_mul_self, zero_add, hcar]

private lemma kaufmanFlip_conj_kaufmanNum_ne (n : ℕ) [NeZero n] (σ : Bool)
    {r s : Fin n} (hrs : s ≠ r) :
    kaufmanFlip n σ r * kaufmanNum n σ s * kaufmanFlip n σ r = kaufmanNum n σ s := by
  have ha1 : kaufmanFlip n σ r * kaufmanMode n σ s = -(kaufmanMode n σ s * kaufmanFlip n σ r) := by
    refine eq_neg_of_add_eq_zero_left ?_
    have h1 := kaufmanMode_anticommute n σ r s
    have h2 := kaufmanMode_adjoint_anticommute n σ r s
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hrs))] at h2
    calc
      kaufmanFlip n σ r * kaufmanMode n σ s + kaufmanMode n σ s * kaufmanFlip n σ r
          = (kaufmanMode n σ r * kaufmanMode n σ s + kaufmanMode n σ s * kaufmanMode n σ r) +
              ((kaufmanMode n σ r)ᴴ * kaufmanMode n σ s +
                kaufmanMode n σ s * (kaufmanMode n σ r)ᴴ) := by
            simp only [kaufmanFlip, add_mul, mul_add]; abel
      _ = 0 := by rw [h1, h2, add_zero]
  have ha2 : kaufmanFlip n σ r * (kaufmanMode n σ s)ᴴ =
      -((kaufmanMode n σ s)ᴴ * kaufmanFlip n σ r) := by
    have h := congrArg conjTranspose ha1
    simp only [conjTranspose_mul, conjTranspose_neg, kaufmanFlip_conjTranspose] at h
    simpa using congrArg Neg.neg h.symm
  have hcomm : kaufmanFlip n σ r * kaufmanNum n σ s = kaufmanNum n σ s * kaufmanFlip n σ r := by
    rw [kaufmanNum_def, ← Matrix.mul_assoc, ha2, neg_mul, Matrix.mul_assoc, ha1, mul_neg, neg_neg,
      ← Matrix.mul_assoc]
  rw [hcomm, Matrix.mul_assoc, kaufmanFlip_mul_self, mul_one]

end Helpers

/-! ### Fock mode and joint occupation projectors -/
section FockProjectors

/-- Single-mode Kaufman Fock occupation projector: `N_r` when `bit = true` and `1 - N_r` when
`bit = false`. -/
noncomputable def fockModeProj (n : ℕ) (σ : Bool) (r : Fin n) (bit : Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  if bit then kaufmanNum n σ r else 1 - kaufmanNum n σ r

/-- Definitional formula for `fockModeProj`. -/
lemma fockModeProj_def (n : ℕ) (σ : Bool) (r : Fin n) (bit : Bool) :
    fockModeProj n σ r bit = if bit then kaufmanNum n σ r else 1 - kaufmanNum n σ r := by
  unfold fockModeProj; rfl

/-- Occupied single-mode projector simplifies to `kaufmanNum`. -/
@[simp] theorem fockModeProj_true (n : ℕ) (σ : Bool) (r : Fin n) :
    fockModeProj n σ r true = kaufmanNum n σ r := by
  unfold fockModeProj; rfl

/-- Unoccupied single-mode projector simplifies to `1 - kaufmanNum`. -/
@[simp] theorem fockModeProj_false (n : ℕ) (σ : Bool) (r : Fin n) :
    fockModeProj n σ r false = 1 - kaufmanNum n σ r := by
  unfold fockModeProj; rfl

/-- Every single-mode Fock projector is Hermitian. -/
theorem fockModeProj_isHermitian (n : ℕ) (σ : Bool) (r : Fin n) (bit : Bool) :
    (fockModeProj n σ r bit).IsHermitian := by
  cases bit <;> simp [Matrix.IsHermitian]

/-- Conjugate transpose of a single-mode Fock projector. -/
@[simp] theorem fockModeProj_conjTranspose (n : ℕ) (σ : Bool) (r : Fin n) (bit : Bool) :
    (fockModeProj n σ r bit)ᴴ = fockModeProj n σ r bit :=
  fockModeProj_isHermitian n σ r bit

/-- Any two single-mode Fock projectors commute. -/
theorem commute_fockModeProj (n : ℕ) [NeZero n] (σ : Bool) (r s : Fin n) (a b : Bool) :
    Commute (fockModeProj n σ r a) (fockModeProj n σ s b) := by
  have h := commute_kaufmanNum n σ r s
  cases a <;> cases b
  · exact (Commute.one_left _).sub_left ((Commute.one_right _).sub_right h)
  · exact (Commute.one_left _).sub_left h
  · exact (Commute.one_right _).sub_right h
  · exact h

/-- Orthogonality and idempotence of single-mode Fock projectors on the same mode. -/
theorem fockModeProj_mul_fockModeProj (n : ℕ) [NeZero n] (σ : Bool) (r : Fin n) (a b : Bool) :
    fockModeProj n σ r a * fockModeProj n σ r b = if a = b then fockModeProj n σ r a else 0 := by
  cases a <;> cases b <;> simp [sub_mul, mul_sub]

/-- Single-mode Fock projectors are idempotent. -/
@[simp] theorem fockModeProj_mul_self (n : ℕ) [NeZero n] (σ : Bool) (r : Fin n) (bit : Bool) :
    fockModeProj n σ r bit * fockModeProj n σ r bit = fockModeProj n σ r bit := by
  simp [fockModeProj_mul_fockModeProj]

/-- Completeness of the two occupation projectors on mode `r`. -/
theorem fockModeProj_add_not (n : ℕ) (σ : Bool) (r : Fin n) :
    fockModeProj n σ r true + fockModeProj n σ r false = 1 := by
  simp

/-- Action of `2 • N_r - 1` on the single-mode Fock projector `fockModeProj n σ r bit`. -/
theorem two_smul_kaufmanNum_sub_one_mul_fockModeProj (n : ℕ) [NeZero n] (σ : Bool)
    (r : Fin n) (bit : Bool) :
    ((2 : ℂ) • kaufmanNum n σ r - 1) * fockModeProj n σ r bit =
      ((if bit then (1 : ℝ) else -1 : ℝ) : ℂ) • fockModeProj n σ r bit := by
  cases bit
  · simp only [fockModeProj_false, Bool.false_eq_true, ↓reduceIte, ofReal_neg, ofReal_one,
      neg_smul, one_smul, sub_mul, mul_sub, smul_mul_assoc, one_mul, mul_one,
      kaufmanNum_mul_self]
    module
  · simp only [fockModeProj_true, ↓reduceIte, ofReal_one, one_smul, sub_mul, smul_mul_assoc,
      one_mul, kaufmanNum_mul_self]
    module

/-- Joint Kaufman Fock occupation projector `∏_r fockModeProj n σ r (b r)` for occupation
configuration `b : Fin n → Bool`. -/
noncomputable def fockProj (n : ℕ) (σ : Bool) (b : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (List.ofFn fun r : Fin n ↦ fockModeProj n σ r (b r)).prod

/-- Definitional formula for `fockProj`. -/
lemma fockProj_def (n : ℕ) (σ : Bool) (b : Fin n → Bool) :
    fockProj n σ b = (List.ofFn fun r : Fin n ↦ fockModeProj n σ r (b r)).prod := by
  unfold fockProj; rfl

/-- Every joint Fock occupation projector is Hermitian. -/
theorem fockProj_isHermitian (n : ℕ) [NeZero n] (σ : Bool) (b : Fin n → Bool) :
    (fockProj n σ b).IsHermitian := by
  rw [Matrix.IsHermitian, fockProj_def, List.ofFn_eq_map]
  refine list_prod_conjTranspose_of_commute _ ?_ ?_
  · rw [List.pairwise_map]
    exact List.pairwise_iff_getElem.mpr fun _ _ _ _ _ ↦
      commute_fockModeProj n σ _ _ (b _) (b _)
  · intro A hA
    rcases List.mem_map.mp hA with ⟨r, _, rfl⟩
    exact fockModeProj_conjTranspose n σ r (b r)

/-- Conjugate transpose of a joint Fock occupation projector. -/
@[simp] theorem fockProj_conjTranspose (n : ℕ) [NeZero n] (σ : Bool) (b : Fin n → Bool) :
    (fockProj n σ b)ᴴ = fockProj n σ b :=
  fockProj_isHermitian n σ b

/-- Mutual orthogonality and idempotence of joint Fock occupation projectors. -/
theorem fockProj_mul_fockProj (n : ℕ) [NeZero n] (σ : Bool) (b b' : Fin n → Bool) :
    fockProj n σ b * fockProj n σ b' = if b = b' then fockProj n σ b else 0 := by
  rw [fockProj_def, fockProj_def, List.ofFn_eq_map, List.ofFn_eq_map,
    list_prod_mul_list_prod_of_commute _ _ _ (fun r _ s _ ↦
      commute_fockModeProj n σ r s (b' r) (b s))]
  by_cases hbb : b = b'
  · subst hbb
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    congr 1
    exact List.map_congr_left fun r _ ↦ fockModeProj_mul_self n σ r (b r)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hbb)]
    have hex : ∃ r : Fin n, b r ≠ b' r := by
      by_contra h
      push Not at h
      exact hbb (funext h)
    rcases hex with ⟨r, hr⟩
    refine List.prod_eq_zero ?_
    refine List.mem_map.mpr ⟨r, List.mem_finRange r, ?_⟩
    rw [fockModeProj_mul_fockModeProj, ite_eq_right_iff.mpr (fun h ↦ absurd h hr)]

/-- Joint Fock occupation projectors are idempotent. -/
@[simp] theorem fockProj_mul_self (n : ℕ) [NeZero n] (σ : Bool) (b : Fin n → Bool) :
    fockProj n σ b * fockProj n σ b = fockProj n σ b := by
  rw [fockProj_mul_fockProj, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- Any two joint Fock occupation projectors commute. -/
theorem commute_fockProj (n : ℕ) [NeZero n] (σ : Bool) (b b' : Fin n → Bool) :
    Commute (fockProj n σ b) (fockProj n σ b') := by
  rw [Commute, SemiconjBy, fockProj_mul_fockProj, fockProj_mul_fockProj]
  by_cases h : b = b'
  · subst h; rfl
  · simp [h, Ne.symm h]

/-- Completeness of the joint Fock occupation projectors: `∑_b fockProj n σ b = 1`. -/
theorem sum_fockProj_eq_one (n : ℕ) (σ : Bool) :
    ∑ b : Fin n → Bool, fockProj n σ b = 1 :=
  sum_ofFn_prod_bool (fun r a ↦ fockModeProj n σ r a) (fun r ↦ fockModeProj_add_not n σ r)

private lemma kaufmanFlip_conj_fockModeProj (n : ℕ) [NeZero n] (σ : Bool)
    (r s : Fin n) (bit : Bool) :
    kaufmanFlip n σ r * fockModeProj n σ s bit * kaufmanFlip n σ r =
      fockModeProj n σ s (if s = r then !bit else bit) := by
  by_cases hsr : s = r
  · subst hsr
    simp only [↓reduceIte]
    cases bit
    · simp only [fockModeProj_false, Bool.not_false, fockModeProj_true, mul_sub, sub_mul,
        mul_one, kaufmanFlip_mul_self, kaufmanFlip_conj_kaufmanNum_same, sub_sub_cancel]
    · simp only [fockModeProj_true, Bool.not_true, fockModeProj_false,
        kaufmanFlip_conj_kaufmanNum_same]
  · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hsr)]
    cases bit
    · simp only [fockModeProj_false, mul_sub, sub_mul, mul_one, kaufmanFlip_mul_self,
        kaufmanFlip_conj_kaufmanNum_ne n σ hsr]
    · simp only [fockModeProj_true, kaufmanFlip_conj_kaufmanNum_ne n σ hsr]

private lemma kaufmanFlip_conj_fockProj (n : ℕ) [NeZero n] (σ : Bool)
    (r : Fin n) (b : Fin n → Bool) :
    kaufmanFlip n σ r * fockProj n σ b * kaufmanFlip n σ r =
      fockProj n σ (Function.update b r !(b r)) := by
  rw [fockProj_def, fockProj_def, List.ofFn_eq_map, List.ofFn_eq_map,
    conj_list_prod_of_invol _ (kaufmanFlip_mul_self n σ r)]
  congr 1
  refine List.map_congr_left fun s _ ↦ ?_
  rw [kaufmanFlip_conj_fockModeProj]
  by_cases hsr : s = r
  · subst hsr; simp
  · simp [hsr]

private lemma fockProj_trace_update (n : ℕ) [NeZero n] (σ : Bool)
    (r : Fin n) (b : Fin n → Bool) :
    (fockProj n σ (Function.update b r !(b r))).trace = (fockProj n σ b).trace := by
  rw [← kaufmanFlip_conj_fockProj, Matrix.trace_mul_cycle, kaufmanFlip_mul_self, one_mul]

private lemma fockProj_trace_eq (n : ℕ) [NeZero n] (σ : Bool) (b b' : Fin n → Bool) :
    (fockProj n σ b).trace = (fockProj n σ b').trace := by
  suffices h : ∀ k : ℕ, k ≤ n → ∀ b₁ b₂ : Fin n → Bool,
      (∀ r : Fin n, k ≤ r.val → b₁ r = b₂ r) →
        (fockProj n σ b₁).trace = (fockProj n σ b₂).trace from
    h n le_rfl b b' (fun r hr ↦ absurd hr (not_le_of_gt r.isLt))
  intro k
  induction k with
  | zero =>
    intro _ b₁ b₂ hagree
    have heq : b₁ = b₂ := funext fun r ↦ hagree r (Nat.zero_le _)
    rw [heq]
  | succ m ih =>
    intro hm b₁ b₂ hagree
    let r₀ : Fin n := ⟨m, by omega⟩
    by_cases hbit : b₁ r₀ = b₂ r₀
    · refine ih (by omega) b₁ b₂ fun r hr ↦ ?_
      rcases eq_or_lt_of_le hr with heq | hlt
      · have : r = r₀ := Fin.ext heq.symm
        rw [this, hbit]
      · exact hagree r hlt
    · rw [← fockProj_trace_update n σ r₀ b₁]
      refine ih (by omega) (Function.update b₁ r₀ !(b₁ r₀)) b₂ fun r hr ↦ ?_
      rcases eq_or_lt_of_le hr with heq | hlt
      · have hr0 : r = r₀ := Fin.ext heq.symm
        rw [hr0, Function.update_self]
        cases h1 : b₁ r₀ <;> cases h2 : b₂ r₀ <;> simp_all
      · have hne : r ≠ r₀ := fun h ↦ by
          have : r.val = m := congrArg Fin.val h
          omega
        rw [Function.update_of_ne hne]
        exact hagree r hlt

/-- Every joint Fock occupation projector has unit trace: `Tr(fockProj n σ b) = 1`. -/
theorem fockProj_trace (n : ℕ) [NeZero n] (σ : Bool) (b : Fin n → Bool) :
    (fockProj n σ b).trace = 1 := by
  have hsum : ∑ b' : Fin n → Bool, (fockProj n σ b').trace =
      ((2 ^ n : ℕ) : ℂ) := by
    rw [← Matrix.trace_sum, sum_fockProj_eq_one, Matrix.trace_one, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hconst : ∑ b' : Fin n → Bool, (fockProj n σ b').trace =
      ((2 ^ n : ℕ) : ℂ) * (fockProj n σ b).trace := by
    calc
      ∑ b' : Fin n → Bool, (fockProj n σ b').trace
          = ∑ _b' : Fin n → Bool, (fockProj n σ b).trace :=
        Finset.sum_congr rfl fun b' _ ↦ fockProj_trace_eq n σ b' b
      _ = ((2 ^ n : ℕ) : ℂ) * (fockProj n σ b).trace := by
        simp [Fintype.card_bool, Fintype.card_fin]
  have hpow : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  exact mul_left_cancel₀ hpow (by rw [← hconst, hsum, mul_one])

/-- Every joint Fock occupation projector is nonzero. -/
theorem fockProj_ne_zero (n : ℕ) [NeZero n] (σ : Bool) (b : Fin n → Bool) :
    fockProj n σ b ≠ 0 := by
  intro h0
  have ht := fockProj_trace n σ b
  rw [h0, Matrix.trace_zero] at ht
  exact zero_ne_one ht

/-- Every joint Fock occupation projector fixes a nonzero vector in the spin Hilbert space. -/
theorem exists_vec_fockProj_mulVec_eq (n : ℕ) [NeZero n] (σ : Bool) (b : Fin n → Bool) :
    ∃ v : (Fin n → Bool) → ℂ, v ≠ 0 ∧ fockProj n σ b *ᵥ v = v := by
  have hne : fockProj n σ b ≠ 0 := fockProj_ne_zero n σ b
  have hex : ∃ i j : Fin n → Bool, fockProj n σ b i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (Matrix.ext fun i j ↦ h i j)
  rcases hex with ⟨i, j, hij⟩
  refine ⟨fun k ↦ fockProj n σ b k j, ?_, ?_⟩
  · intro hv
    exact hij (congrFun hv i)
  · ext k
    have hid := congrFun (congrFun (fockProj_mul_self n σ b) k) j
    simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct] using hid

end FockProjectors

/-! ### Configuration parity, diagonal action, and Kaufman sector traces -/
section ParityAndTraces

/-- Fermion-parity sign `∏_r (±1)` of an occupation configuration `b : Fin n → Bool`. -/
def fockConfigSign {n : ℕ} (b : Fin n → Bool) : ℝ :=
  ∏ r : Fin n, if b r then (1 : ℝ) else -1

/-- Definitional formula for `fockConfigSign`. -/
lemma fockConfigSign_def {n : ℕ} (b : Fin n → Bool) :
    fockConfigSign b = ∏ r : Fin n, if b r then (1 : ℝ) else -1 := by
  unfold fockConfigSign; rfl

/-- Boolean parity of an occupation configuration `b : Fin n → Bool`, equal to `true` when the
number of unoccupied (`false`) modes is even and `false` when it is odd. -/
def fockConfigParity {n : ℕ} (b : Fin n → Bool) : Bool :=
  (Finset.univ.filter fun r : Fin n ↦ !b r).card % 2 == 0

/-- Definitional formula for `fockConfigParity`. -/
lemma fockConfigParity_def {n : ℕ} (b : Fin n → Bool) :
    fockConfigParity b = ((Finset.univ.filter fun r : Fin n ↦ !b r).card % 2 == 0) := by
  unfold fockConfigParity; rfl

/-- Parity sign expressed as a power of `-1` by the number of unoccupied modes. -/
theorem fockConfigSign_eq_neg_one_pow {n : ℕ} (b : Fin n → Bool) :
    fockConfigSign b = (-1 : ℝ) ^ (Finset.univ.filter fun r : Fin n ↦ !b r).card := by
  rw [fockConfigSign_def, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r ↦ b r = true)]
  have h1 : ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ b r = true),
      (if b r then (1 : ℝ) else -1) = 1 :=
    Finset.prod_eq_one fun r hr ↦ by simp [(Finset.mem_filter.mp hr).2]
  have h2 : Finset.univ.filter (fun r : Fin n ↦ ¬ b r = true) =
      Finset.univ.filter (fun r : Fin n ↦ !b r) := by
    ext r; simp
  rw [h1, one_mul, h2]
  calc
    ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ !b r), (if b r then (1 : ℝ) else -1)
        = ∏ _r ∈ Finset.univ.filter (fun r : Fin n ↦ !b r), (-1 : ℝ) := by
          refine Finset.prod_congr rfl fun r hr ↦ ?_
          have hb : b r = false := by simpa using (Finset.mem_filter.mp hr).2
          simp [hb]
    _ = (-1 : ℝ) ^ (Finset.univ.filter fun r : Fin n ↦ !b r).card := by
          rw [Finset.prod_const]

/-- Equality between `fockConfigSign` and the `±1` branch of `fockConfigParity`. -/
theorem fockConfigSign_eq_ite_parity {n : ℕ} (b : Fin n → Bool) :
    fockConfigSign b = if fockConfigParity b then (1 : ℝ) else -1 := by
  rw [fockConfigSign_eq_neg_one_pow, fockConfigParity_def]
  set k := (Finset.univ.filter fun r : Fin n ↦ !b r).card
  by_cases hk : k % 2 = 0
  · simp [hk, Even.neg_one_pow (Nat.even_iff.mpr hk)]
  · have hodd : k % 2 = 1 := by omega
    simp [hk, Odd.neg_one_pow (Nat.odd_iff.mpr hodd)]

/-- The fully occupied configuration `fun _ ↦ true` has even (`true`) parity for every `n`. -/
@[simp] theorem fockConfigParity_const_true (n : ℕ) :
    fockConfigParity (fun _ : Fin n ↦ true) = true := by
  simp [fockConfigParity_def]

/-- `fockConfigParity b = true` if and only if `0 < fockConfigSign b`. -/
theorem fockConfigParity_eq_true_iff {n : ℕ} (b : Fin n → Bool) :
    fockConfigParity b = true ↔ 0 < fockConfigSign b := by
  rw [fockConfigSign_eq_ite_parity]
  cases fockConfigParity b <;> norm_num

/-- Action of `2 • N_r - 1` on a joint Fock occupation projector `fockProj n σ b`. -/
theorem two_smul_kaufmanNum_sub_one_mul_fockProj (n : ℕ) [NeZero n] (σ : Bool)
    (r : Fin n) (b : Fin n → Bool) :
    ((2 : ℂ) • kaufmanNum n σ r - 1) * fockProj n σ b =
      ((if b r then (1 : ℝ) else -1 : ℝ) : ℂ) • fockProj n σ b := by
  rw [fockProj_def, List.ofFn_eq_map]
  refine mul_list_prod_eq_smul_of_mem (List.finRange n) (fun s ↦ fockModeProj n σ s (b s))
    ((2 : ℂ) • kaufmanNum n σ r - 1) ((if b r then (1 : ℝ) else -1 : ℝ) : ℂ) r
    (List.mem_finRange r) ?_ (two_smul_kaufmanNum_sub_one_mul_fockModeProj n σ r (b r))
  intro s _
  have hcomm : Commute (kaufmanNum n σ r) (fockModeProj n σ s (b s)) :=
    commute_fockModeProj n σ r s true (b s)
  exact (hcomm.smul_left (2 : ℂ)).sub_left (Commute.one_left _)

/-- Eigenvalue action of the global spin-flip operator `spinFlipOp n` on `fockProj n σ b`. -/
theorem spinFlipOp_mul_fockProj (n : ℕ) [NeZero n] (σ : Bool) (b : Fin n → Bool) :
    spinFlipOp n * fockProj n σ b =
      (if fockConfigParity b then (1 : ℂ) else -1) • fockProj n σ b := by
  rw [spinFlipOp_eq_prod_kaufmanNum n σ, List.ofFn_eq_map,
    list_prod_mul_eq_smul (List.finRange n)
      (fun r ↦ (2 : ℂ) • kaufmanNum n σ r - 1)
      (fun r ↦ ((if b r then (1 : ℝ) else -1 : ℝ) : ℂ))
      (fockProj n σ b)
      (fun r _ ↦ two_smul_kaufmanNum_sub_one_mul_fockProj n σ r b)]
  congr 1
  rw [← List.ofFn_eq_map, list_prod_ofFn_eq_finset_prod, ← ofReal_prod, ← fockConfigSign_def,
    fockConfigSign_eq_ite_parity]
  cases fockConfigParity b <;> simp

/-- Action of the parity sector projector `sectorProj n σ` on `fockProj n σ b`. -/
theorem sectorProj_mul_fockProj (n : ℕ) [NeZero n] (σ : Bool) (b : Fin n → Bool) :
    sectorProj n σ * fockProj n σ b =
      if fockConfigParity b = σ then fockProj n σ b else 0 := by
  rw [sectorProj_def, smul_mul_assoc, add_mul, one_mul, smul_mul_assoc, spinFlipOp_mul_fockProj]
  cases σ <;> cases fockConfigParity b <;> simp <;> module

/-- Eigenvalue action of a single-mode Kaufman exponential on `fockProj n σ b`. -/
theorem exp_kaufmanNum_mode_mul_fockProj (n : ℕ) [NeZero n] (σ : Bool)
    (r : Fin n) (x : ℝ) (b : Fin n → Bool) :
    NormedSpace.exp ((x : ℂ) • ((2 : ℂ) • kaufmanNum n σ r - 1)) * fockProj n σ b =
      (Real.exp ((if b r then (1 : ℝ) else -1) * x) : ℂ) • fockProj n σ b := by
  have hsq : ((2 : ℂ) • kaufmanNum n σ r - 1) * ((2 : ℂ) • kaufmanNum n σ r - 1) = 1 := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      kaufmanNum_mul_self]
    module
  rw [matrix_exp_smul_of_sq_eq_one hsq (x : ℂ), add_mul, smul_mul_assoc, one_mul, smul_mul_assoc,
    two_smul_kaufmanNum_sub_one_mul_fockProj, smul_smul, ← add_smul, ← ofReal_cosh, ← ofReal_sinh]
  congr 1
  cases b r
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
    rw [← ofReal_mul, ← ofReal_add]
    exact congrArg Complex.ofReal (by linarith [Real.cosh_sub_sinh x])
  · simp only [↓reduceIte, one_mul, ofReal_one, mul_one, ← ofReal_add, Real.cosh_add_sinh]

/-- Eigenvalue action of a commuting product of mode exponentials on `fockProj n σ b`. -/
theorem exp_kaufmanNum_mul_fockProj (n : ℕ) [NeZero n] (σ : Bool)
    (c : Fin n → ℝ) (b : Fin n → Bool) :
    (List.ofFn fun r : Fin n ↦
        NormedSpace.exp ((c r : ℂ) • ((2 : ℂ) • kaufmanNum n σ r - 1))).prod *
      fockProj n σ b =
      (Real.exp (∑ r : Fin n, (if b r then (1 : ℝ) else -1) * c r) : ℂ) • fockProj n σ b := by
  rw [List.ofFn_eq_map,
    list_prod_mul_eq_smul (List.finRange n)
      (fun r ↦ NormedSpace.exp ((c r : ℂ) • ((2 : ℂ) • kaufmanNum n σ r - 1)))
      (fun r ↦ (Real.exp ((if b r then (1 : ℝ) else -1) * c r) : ℂ))
      (fockProj n σ b)
      (fun r _ ↦ exp_kaufmanNum_mode_mul_fockProj n σ r (c r) b)]
  congr 1
  rw [← List.ofFn_eq_map, list_prod_ofFn_eq_finset_prod, ← ofReal_prod, Real.exp_sum]

/-- Diagonal spectral expansion of a parity-projected product of mode exponentials in the Fock
projector basis. -/
theorem sectorProj_mul_prod_exp_kaufmanNum (n : ℕ) [NeZero n] (σ : Bool) (c : Fin n → ℝ) :
    sectorProj n σ *
      (List.ofFn fun r : Fin n ↦
        NormedSpace.exp ((c r : ℂ) • ((2 : ℂ) • kaufmanNum n σ r - 1))).prod =
      ∑ b ∈ Finset.univ.filter (fun b ↦ fockConfigParity b = σ),
        (Real.exp (∑ r : Fin n, (if b r then (1 : ℝ) else -1) * c r) : ℂ) • fockProj n σ b := by
  set E := (List.ofFn fun r : Fin n ↦
    NormedSpace.exp ((c r : ℂ) • ((2 : ℂ) • kaufmanNum n σ r - 1))).prod
  calc
    sectorProj n σ * E = (sectorProj n σ * E) * 1 := (mul_one _).symm
    _ = (sectorProj n σ * E) * ∑ b : Fin n → Bool, fockProj n σ b := by
      rw [sum_fockProj_eq_one n σ]
    _ = ∑ b : Fin n → Bool, sectorProj n σ * (E * fockProj n σ b) := by
      simp_rw [Finset.mul_sum, Matrix.mul_assoc]
    _ = ∑ b : Fin n → Bool,
          (Real.exp (∑ r : Fin n, (if b r then (1 : ℝ) else -1) * c r) : ℂ) •
            (sectorProj n σ * fockProj n σ b) := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [exp_kaufmanNum_mul_fockProj, mul_smul_comm]
    _ = ∑ b ∈ Finset.univ.filter (fun b ↦ fockConfigParity b = σ),
          (Real.exp (∑ r : Fin n, (if b r then (1 : ℝ) else -1) * c r) : ℂ) • fockProj n σ b := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [sectorProj_mul_fockProj]
      split_ifs <;> simp

/-- Trace of a parity-projected product of diagonal Kaufman mode exponentials as the filtered
configuration sum. -/
theorem trace_sectorProj_mul_prod_exp_kaufmanNum (n : ℕ) [NeZero n] (σ : Bool) (c : Fin n → ℝ) :
    (sectorProj n σ *
      (List.ofFn fun r : Fin n ↦
        NormedSpace.exp ((c r : ℂ) • ((2 : ℂ) • kaufmanNum n σ r - 1))).prod).trace =
      ∑ b ∈ Finset.univ.filter (fun b ↦ fockConfigParity b = σ),
        (Real.exp (∑ r : Fin n, (if b r then (1 : ℝ) else -1) * c r) : ℂ) := by
  rw [sectorProj_mul_prod_exp_kaufmanNum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.trace_smul, fockProj_trace, smul_eq_mul, mul_one]

/-- Kaufman parity-filtered exponential sum identity in terms of hyperbolic cosines and sines. -/
theorem sum_exp_fockConfigParity_eq (n : ℕ) (σ : Bool) (c : Fin n → ℝ) :
    ∑ b ∈ Finset.univ.filter (fun b ↦ fockConfigParity b = σ),
        Real.exp (∑ r : Fin n, (if b r then (1 : ℝ) else -1) * c r) =
      (1 / 2 : ℝ) * ((∏ r : Fin n, 2 * Real.cosh (c r)) +
        (if σ then (1 : ℝ) else -1) * (∏ r : Fin n, 2 * Real.sinh (c r))) := by
  have hcosh : ∑ b : Fin n → Bool, Real.exp (∑ r : Fin n, (if b r then (1 : ℝ) else -1) * c r) =
      ∏ r : Fin n, 2 * Real.cosh (c r) := by
    simp_rw [Real.exp_sum]
    rw [← Fintype.prod_sum (fun r (a : Bool) ↦ Real.exp ((if a then (1 : ℝ) else -1) * c r))]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp [Real.cosh_eq]
    ring
  have hsinh : ∑ b : Fin n → Bool,
      fockConfigSign b * Real.exp (∑ r : Fin n, (if b r then (1 : ℝ) else -1) * c r) =
      ∏ r : Fin n, 2 * Real.sinh (c r) := by
    simp_rw [fockConfigSign_def, Real.exp_sum, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun r (a : Bool) ↦
      (if a then (1 : ℝ) else -1) * Real.exp ((if a then (1 : ℝ) else -1) * c r))]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp [Real.sinh_eq]
    ring
  have hind (b : Fin n → Bool) :
      (if fockConfigParity b = σ then (1 : ℝ) else 0) =
        (1 / 2 : ℝ) * (1 + (if σ then (1 : ℝ) else -1) * fockConfigSign b) := by
    rw [fockConfigSign_eq_ite_parity]
    cases σ <;> cases fockConfigParity b <;> norm_num
  rw [Finset.sum_filter]
  calc
    ∑ b : Fin n → Bool, (if fockConfigParity b = σ then
        Real.exp (∑ r : Fin n, (if b r then (1 : ℝ) else -1) * c r) else 0)
        = ∑ b : Fin n → Bool, (if fockConfigParity b = σ then (1 : ℝ) else 0) *
            Real.exp (∑ r : Fin n, (if b r then (1 : ℝ) else -1) * c r) := by
          refine Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> simp
    _ = ∑ b : Fin n → Bool, (1 / 2 : ℝ) *
          (Real.exp (∑ r : Fin n, (if b r then (1 : ℝ) else -1) * c r) +
            (if σ then (1 : ℝ) else -1) *
              (fockConfigSign b *
                Real.exp (∑ r : Fin n, (if b r then (1 : ℝ) else -1) * c r))) := by
          refine Finset.sum_congr rfl fun b _ ↦ by rw [hind b]; ring
    _ = (1 / 2 : ℝ) * ((∑ b : Fin n → Bool,
          Real.exp (∑ r : Fin n, (if b r then (1 : ℝ) else -1) * c r)) +
        (if σ then (1 : ℝ) else -1) * (∑ b : Fin n → Bool,
          fockConfigSign b * Real.exp (∑ r : Fin n, (if b r then (1 : ℝ) else -1) * c r))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = (1 / 2 : ℝ) * ((∏ r : Fin n, 2 * Real.cosh (c r)) +
          (if σ then (1 : ℝ) else -1) * (∏ r : Fin n, 2 * Real.sinh (c r))) := by
          rw [hcosh, hsinh]

/-- Closed-form Kaufman hyperbolic product formula for the parity-sector trace of diagonal
fermionic exponentials. -/
theorem trace_sectorProj_mul_prod_exp_kaufmanNum_eq_cosh_sinh
    (n : ℕ) [NeZero n] (σ : Bool) (c : Fin n → ℝ) :
    (sectorProj n σ *
      (List.ofFn fun r : Fin n ↦
        NormedSpace.exp ((c r : ℂ) • ((2 : ℂ) • kaufmanNum n σ r - 1))).prod).trace =
      (((1 / 2 : ℝ) * ((∏ r : Fin n, 2 * Real.cosh (c r)) +
        (if σ then (1 : ℝ) else -1) * (∏ r : Fin n, 2 * Real.sinh (c r))) : ℝ) : ℂ) := by
  rw [trace_sectorProj_mul_prod_exp_kaufmanNum, ← ofReal_sum, sum_exp_fockConfigParity_eq]

end ParityAndTraces

end Papers.arxiv_2607_16735
