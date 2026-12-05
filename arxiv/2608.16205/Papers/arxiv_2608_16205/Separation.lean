module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sixuan Gu, Wei Qi, Yaoyu Cheng, "Transpose
   Symmetry of Injectivity over Commutative Semirings", arXiv:2608.16205,
   https://arxiv.org/abs/2608.16205. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16205.ParityDet
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Summand Separation and One-Column Separation over Commutative Semirings

This module formalizes Sections 3 and 4 of Sixuan Gu, Wei Qi, and Yaoyu Cheng, *Transpose
Symmetry of Injectivity over Commutative Semirings* (`arXiv:2608.16205`).

When $R$ is a commutative semiring without additive cancellation, $Ax = Ay$ does not directly yield
$A(x - y) = 0$. Instead, for an $n \times n$ matrix $A$ ($n \ge 2$) whose transpose $A^T$ is
injective, downward induction on minor size $m$ from $n - 1$ to $1$ using the parity-minor
symmetrizer $L^e_{I,J}(v)$ separates every matrix summand: $a_{pq} x_q = a_{pq} y_q$. A second
downward induction on the balanced minor relation $\mathrm{Bal}_{r,s}(M)$ from $m = n$ to $m = 1$
then deduces $r = s$ from columnwise product equality $a_{iq} r = a_{iq} s$ ($1 \le i \le n$).

## Main declarations

* `Papers.arxiv_2608_16205.deltaCol`: indicator $\delta_j \in \mathbb{Z}/2\mathbb{Z}$ of a
  distinguished column $q$.
* `Papers.arxiv_2608_16205.appendCol`: ordered $m$-tuple $(J, j)$ formed by appending $j$ to an
  ordered $(m - 1)$-tuple $J$ for $m \ge 1$.
* `Papers.arxiv_2608_16205.parityMinorSymmetrizer`: parity-minor symmetrizer $L^e_{I,J}(v)$ from
  equation (3.1).
* `Papers.arxiv_2608_16205.parityMinorSymmetrizer_eq`: equation (3.2), equality
  $L^e_{I,J}(x) = L^e_{I,J}(y)$ for $1 \le m \le n - 1$ when $A^T$ is injective and $Ax = Ay$.
* `Papers.arxiv_2608_16205.summand_separation`: Lemma 3, $a_{pq} x_q = a_{pq} y_q$ for all
  $1 \le p, q \le n$.
* `Papers.arxiv_2608_16205.Bal`: balancedness predicate $\mathrm{Bal}_{r,s}(M)$ from
  equation (4.1).
* `Papers.arxiv_2608_16205.one_column_separation`: Lemma 5, $a_{iq} r = a_{iq} s$ for all $i$
  implies $r = s$ when $A^T$ is injective.

## Source correspondence

* Section 3, equation (3.1): `deltaCol`, `appendCol`, `parityMinorSymmetrizer`.
* Section 3, equation (3.2): `parityMinorSymmetrizer_eq`.
* Section 3, Lemma 3: `summand_separation`.
* Section 4, equation (4.1): `Bal`, `bal_iff`.
* Section 4, Lemma 5: `one_column_separation`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_16205

open scoped Matrix

/-! ### Column indicator and tuple helpers -/

/-- Column indicator `δ_j ∈ ZMod 2` equal to `1` when `j = q` and `0` otherwise. -/
def deltaCol {n : ℕ} (q j : Fin n) : ZMod 2 :=
  if j = q then 1 else 0

@[simp]
theorem deltaCol_self {n : ℕ} (q : Fin n) : deltaCol q q = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

@[simp]
theorem deltaCol_of_ne {n : ℕ} {q j : Fin n} (h : j ≠ q) : deltaCol q j = 0 :=
  ite_eq_right_iff.mpr fun h' ↦ absurd h' h

private theorem deltaCol_add_one_of_or {n : ℕ} {q i j : Fin n} (hij : i ≠ j)
    (hq : i = q ∨ j = q) : deltaCol q j + 1 = deltaCol q i := by
  rcases hq with rfl | rfl
  · simp [hij.symm]
  · simp only [deltaCol_self, deltaCol_of_ne hij]
    decide

private def snocVec {n r : ℕ} (J : Fin r → Fin n) (j : Fin n) : Fin (r + 1) → Fin n :=
  Fin.snoc J j

@[simp]
private theorem snocVec_last {n r : ℕ} (J : Fin r → Fin n) (j : Fin n) :
    snocVec J j (Fin.last r) = j := by
  simp [snocVec]

@[simp]
private theorem snocVec_castSucc {n r : ℕ} (J : Fin r → Fin n) (j : Fin n) (c : Fin r) :
    snocVec J j c.castSucc = J c := by
  simp [snocVec]

/-- Append a column `j` at the end of an ordered `(m - 1)`-tuple `J` to obtain an ordered
`m`-tuple `(J, j)` for `1 ≤ m`. -/
def appendCol {n m : ℕ} (_hm : 1 ≤ m) (J : Fin (m - 1) → Fin n) (j : Fin n) (c : Fin m) :
    Fin n :=
  if h : c.val < m - 1 then J ⟨c.val, h⟩ else j

private theorem appendCol_last {n m : ℕ} (hm : 1 ≤ m) (J : Fin (m - 1) → Fin n) (j : Fin n) :
    appendCol hm J j ⟨m - 1, by omega⟩ = j := by
  simp [appendCol]

private theorem appendCol_castLT {n m : ℕ} (hm : 1 ≤ m) (J : Fin (m - 1) → Fin n) (j : Fin n)
    (c : Fin (m - 1)) :
    appendCol hm J j (c.castLT (by omega)) = J c := by
  simp [appendCol]

private theorem appendCol_succ {n k : ℕ} (J : Fin k → Fin n) (j : Fin n) :
    appendCol (by omega : 1 ≤ k + 1) J j = snocVec J j := by
  funext c
  refine Fin.lastCases ?_ ?_ c
  · simp [appendCol, snocVec]
  · intro c'
    rw [snocVec_castSucc]
    exact appendCol_castLT (by omega : 1 ≤ k + 1) J j c'

private theorem appendCol_injective {n m : ℕ} (hm : 1 ≤ m) {J : Fin (m - 1) → Fin n}
    (hJ : Function.Injective J) {z : Fin n} (hz : z ∉ Set.range J) :
    Function.Injective (appendCol hm J z) := by
  intro a b hab
  simp only [appendCol] at hab
  split_ifs at hab with ha hb hb
  · have hidx : (⟨a.val, ha⟩ : Fin (m - 1)) = ⟨b.val, hb⟩ := hJ hab
    exact Fin.ext (Fin.mk.inj hidx)
  · exact absurd ⟨⟨a.val, ha⟩, hab⟩ hz
  · exact absurd ⟨⟨b.val, hb⟩, hab.symm⟩ hz
  · have ha_lt : a.val < m := a.isLt
    have hb_lt : b.val < m := b.isLt
    ext
    omega

private theorem range_appendCol {n m : ℕ} (hm : 1 ≤ m) (J : Fin (m - 1) → Fin n) (z : Fin n) :
    Set.range (appendCol hm J z) = insert z (Set.range J) := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff]
  constructor
  · rintro ⟨c, rfl⟩
    simp only [appendCol]
    split_ifs with hc
    · right; exact ⟨⟨c.val, hc⟩, rfl⟩
    · left; rfl
  · rintro (hx | ⟨c', rfl⟩)
    · subst hx
      exact ⟨⟨m - 1, by omega⟩, appendCol_last hm J x⟩
    · exact ⟨c'.castLT (by omega), appendCol_castLT hm J z c'⟩

private theorem snocVec_injective {n r : ℕ} {I : Fin r → Fin n} (hI : Function.Injective I)
    {τ : Fin n} (hτ : τ ∉ Set.range I) :
    Function.Injective (snocVec I τ) := by
  intro a b hab
  revert hab
  refine Fin.lastCases ?_ ?_ a
  · refine Fin.lastCases ?_ ?_ b
    · intro _; rfl
    · intro b' hab
      rw [snocVec_last, snocVec_castSucc] at hab
      exact absurd ⟨b', hab.symm⟩ hτ
  · intro a'
    refine Fin.lastCases ?_ ?_ b
    · intro hab
      rw [snocVec_castSucc, snocVec_last] at hab
      exact absurd ⟨a', hab⟩ hτ
    · intro b' hab
      rw [snocVec_castSucc, snocVec_castSucc] at hab
      rw [hI hab]

private theorem exists_not_mem_range_of_lt {n r : ℕ} (hr : r < n) (I : Fin r → Fin n) :
    ∃ τ : Fin n, τ ∉ Set.range I := by
  by_contra h
  push Not at h
  have hsurj : Function.Surjective I := fun x ↦ h x
  have hcard := Fintype.card_le_of_surjective I hsurj
  simp at hcard
  omega

private theorem snocVec_snocVec_swap_last {n r : ℕ} (J : Fin r → Fin n) (i j : Fin n)
    (b : Fin (r + 2)) :
    snocVec (snocVec J j) i
      (Equiv.swap (Fin.last r).castSucc (Fin.last (r + 1)) b) =
    snocVec (snocVec J i) j b := by
  refine Fin.lastCases ?_ ?_ b
  · simp
  · intro b'
    refine Fin.lastCases ?_ ?_ b'
    · simp
    · intro a
      have hne1 : a.castSucc.castSucc ≠ (Fin.last r).castSucc := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      have hne2 : a.castSucc.castSucc ≠ Fin.last (r + 1) := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      simp

private theorem parityDet_zmod2_eq_of_eq_cols {R : Type*} [NonUnitalCommSemiring R] {r : ℕ}
    (hr : 1 ≤ r) (M : Matrix (Fin r) (Fin r) R) {c₁ c₂ : Fin r} (hc : c₁ ≠ c₂)
    (heq : ∀ i, M i c₁ = M i c₂) (e₁ e₂ : ZMod 2) :
    parityDet hr e₁ M = parityDet hr e₂ M := by
  have h01 := parityDet_eq_of_eq_cols hr M hc heq
  fin_cases e₁ <;> fin_cases e₂ <;> first | rfl | exact h01 | exact h01.symm

/-! ### Section 3: Parity-minor symmetrizer and summand separation -/

/-- The parity-minor symmetrizer `L^e_{I, J}(v)` from equation (3.1):
`L^e_{I, J}(v) = ∑ j, Δ_{e + δ_j}(A_{I, (J, j)}) * v j`. -/
def parityMinorSymmetrizer {n m : ℕ} (hm : 1 ≤ m) {R : Type*} [NonUnitalCommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (q : Fin n) (I : Fin m → Fin n)
    (J : Fin (m - 1) → Fin n) (e : ZMod 2) (v : Fin n → R) : R :=
  ∑ j : Fin n, parityDet hm (e + deltaCol q j) (A.submatrix I (appendCol hm J j)) * v j

private theorem parityMinorSymmetrizer_congr_dim {n m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (h : m₁ = m₂) {R : Type*} [NonUnitalCommSemiring R] (A : Matrix (Fin n) (Fin n) R)
    (q : Fin n) (I : Fin m₁ → Fin n) (J : Fin (m₁ - 1) → Fin n) (e : ZMod 2)
    (v : Fin n → R) :
    parityMinorSymmetrizer hm₁ A q I J e v =
      parityMinorSymmetrizer hm₂ A q (I ∘ Fin.cast h.symm)
        (J ∘ Fin.cast (by omega : m₂ - 1 = m₁ - 1)) e v := by
  subst h
  rfl

/-- Base case `m = n - 1` of equation (3.2), constructed via the auxiliary matrix `B` in
equations (3.3)–(3.5). -/
private theorem parityMinorSymmetrizer_eq_top {r : ℕ} {R : Type*} [NonUnitalCommSemiring R]
    (A : Matrix (Fin (r + 2)) (Fin (r + 2)) R) (hAT : Function.Injective Aᵀ.mulVec)
    {x y : Fin (r + 2) → R} (hxy : A *ᵥ x = A *ᵥ y) (q : Fin (r + 2))
    (I : Fin (r + 1) → Fin (r + 2)) (hI : Function.Injective I)
    (J : Fin r → Fin (r + 2)) (hqJ : q ∉ Set.range J)
    (e : ZMod 2) :
    parityMinorSymmetrizer (by omega : 1 ≤ r + 1) A q I J e x =
      parityMinorSymmetrizer (by omega : 1 ≤ r + 1) A q I J e y := by
  obtain ⟨ρ, hρ⟩ := exists_not_mem_range_of_lt (by omega : r + 1 < r + 2) I
  let H : Fin (r + 2) → Fin (r + 2) := snocVec I ρ
  have hH_inj : Function.Injective H := snocVec_injective hI hρ
  let H_perm : Equiv.Perm (Fin (r + 2)) :=
    Equiv.ofBijective H ((Fintype.bijective_iff_injective_and_card H).mpr ⟨hH_inj, rfl⟩)
  have hH_perm : ∀ t, H_perm t = H t := fun _ ↦ rfl
  let B : Matrix (Fin (r + 2)) (Fin (r + 2)) R := fun i j ↦
    let t := H_perm.symm i
    parityDet (by omega : 1 ≤ r + 1)
      (e + deltaCol q j + (t.val : ZMod 2) + ((r + 1 : ℕ) : ZMod 2))
      (A.submatrix (H ∘ t.succAbove) (snocVec J j))
  have hATB_entry : ∀ i j : Fin (r + 2),
      (Aᵀ * B) i j =
        parityDet (by omega : 1 ≤ r + 2) (e + deltaCol q j)
          (A.submatrix H (snocVec (snocVec J j) i)) := by
    intro i j
    rw [Matrix.mul_apply, ← Equiv.sum_comp H_perm]
    have hlap := parityDet_laplace_lastCol (e + deltaCol q j)
      (A.submatrix H (snocVec (snocVec J j) i))
    rw [hlap]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hsymm : H_perm.symm (H_perm t) = t := H_perm.symm_apply_apply t
    have hcol : (A.submatrix H (snocVec (snocVec J j) i)) t (Fin.last (r + 1)) =
        Aᵀ i (H_perm t) := by
      simp [H_perm]
    have hsub : (A.submatrix H (snocVec (snocVec J j) i)).submatrix
        t.succAbove (Fin.last (r + 1)).succAbove =
        A.submatrix (H ∘ t.succAbove) (snocVec J j) := by
      ext a b
      rw [Fin.succAbove_last]
      simp [Matrix.submatrix_apply, Function.comp_apply]
    dsimp only [B]
    rw [hsymm, hcol, hsub]
  have hATB_symm : ∀ i j : Fin (r + 2), (Aᵀ * B) i j = (Aᵀ * B) j i := by
    intro i j
    rw [hATB_entry i j, hATB_entry j i]
    let c₁ : Fin (r + 2) := (Fin.last r).castSucc
    let c₂ : Fin (r + 2) := Fin.last (r + 1)
    have hc : c₁ ≠ c₂ := by
      intro h
      have := congrArg Fin.val h
      simp [c₁, c₂] at this
    have hswap : (fun a b ↦
        (A.submatrix H (snocVec (snocVec J i) j)) a (Equiv.swap c₁ c₂ b)) =
        A.submatrix H (snocVec (snocVec J j) i) := by
      ext a b
      simp only [Matrix.submatrix_apply]
      rw [snocVec_snocVec_swap_last]
    rw [← hswap, parityDet_swapCols (by omega : 1 ≤ r + 2) (e + deltaCol q j)
      (A.submatrix H (snocVec (snocVec J i) j)) hc]
    by_cases hinj : Function.Injective (snocVec (snocVec J i) j)
    · have hsurj : Function.Surjective (snocVec (snocVec J i) j) :=
        (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩ |>.2
      obtain ⟨b, hb⟩ := hsurj q
      have hij : i ≠ j := by
        intro h
        have heq_c : snocVec (snocVec J i) j c₁ = snocVec (snocVec J i) j c₂ := by
          simp [c₁, c₂, h]
        exact hc (hinj heq_c)
      have hq_ij : i = q ∨ j = q := by
        revert hb
        refine Fin.lastCases ?_ ?_ b
        · intro hb; rw [snocVec_last] at hb; exact Or.inr hb
        · intro b'
          refine Fin.lastCases ?_ ?_ b'
          · intro hb; rw [snocVec_castSucc, snocVec_last] at hb; exact Or.inl hb
          · intro a hb
            rw [snocVec_castSucc, snocVec_castSucc] at hb
            exact absurd ⟨a, hb⟩ hqJ
      have hdelta : e + deltaCol q j + 1 = e + deltaCol q i := by
        rw [add_assoc, deltaCol_add_one_of_or hij hq_ij]
      rw [hdelta]
    · simp only [Function.Injective, not_forall] at hinj
      obtain ⟨b₁, b₂, hb_eq, hb_ne⟩ := hinj
      exact parityDet_zmod2_eq_of_eq_cols (by omega : 1 ≤ r + 2)
        (A.submatrix H (snocVec (snocVec J i) j)) hb_ne
        (fun a ↦ by simp [Matrix.submatrix_apply, hb_eq]) _ _
  have hcomm : Aᵀ * B = Bᵀ * A := by
    ext i j
    rw [hATB_symm i j, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_comm]
  have hBxBy : B *ᵥ x = B *ᵥ y := by
    apply hAT
    calc
      Aᵀ *ᵥ (B *ᵥ x) = (Aᵀ * B) *ᵥ x := Matrix.mulVec_mulVec x Aᵀ B
      _ = (Bᵀ * A) *ᵥ x := by rw [hcomm]
      _ = Bᵀ *ᵥ (A *ᵥ x) := (Matrix.mulVec_mulVec x Bᵀ A).symm
      _ = Bᵀ *ᵥ (A *ᵥ y) := by rw [hxy]
      _ = (Bᵀ * A) *ᵥ y := Matrix.mulVec_mulVec y Bᵀ A
      _ = (Aᵀ * B) *ᵥ y := by rw [hcomm]
      _ = Aᵀ *ᵥ (B *ᵥ y) := (Matrix.mulVec_mulVec y Aᵀ B).symm
  have hrow := congrFun hBxBy ρ
  have hEval : ∀ v : Fin (r + 2) → R,
      (B *ᵥ v) ρ = parityMinorSymmetrizer (by omega : 1 ≤ r + 1) A q I J e v := by
    intro v
    simp only [Matrix.mulVec, dotProduct, B, parityMinorSymmetrizer]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hρH : H_perm.symm ρ = Fin.last (r + 1) := by
      apply H_perm.injective
      rw [H_perm.apply_symm_apply, hH_perm]
      simp [H]
    have hpar0 : e + deltaCol q j + ((Fin.last (r + 1)).val : ZMod 2) +
        ((r + 1 : ℕ) : ZMod 2) = e + deltaCol q j := by
      simp only [Fin.val_last]
      rw [add_assoc (e + deltaCol q j), CharTwo.add_self_eq_zero, add_zero]
    have hsubI : A.submatrix (H ∘ (Fin.last (r + 1)).succAbove) (snocVec J j) =
        A.submatrix I (appendCol (by omega : 1 ≤ r + 1) J j) := by
      ext a b
      rw [Fin.succAbove_last, appendCol_succ]
      simp [Matrix.submatrix_apply, H]
    rw [hρH, hpar0, hsubI]
  rw [← hEval x, ← hEval y, hrow]

/-- Downward inductive step `m + 1 → m` for equation (3.2), constructed via the supported vector
`U(v)` in equations (3.6)–(3.8). -/
private theorem parityMinorSymmetrizer_eq_step {n m : ℕ} (hm : 1 ≤ m) (hmn : m + 1 < n)
    {R : Type*} [NonUnitalCommSemiring R] (A : Matrix (Fin n) (Fin n) R)
    (hAT : Function.Injective Aᵀ.mulVec) {x y : Fin n → R} (hxy : A *ᵥ x = A *ᵥ y)
    (q : Fin n)
    (ih : ∀ (I' : Fin (m + 1) → Fin n), Function.Injective I' →
      ∀ (J' : Fin m → Fin n), Function.Injective J' → q ∉ Set.range J' →
      ∀ e' : ZMod 2,
        parityMinorSymmetrizer (by omega : 1 ≤ m + 1) A q I' J' e' x =
          parityMinorSymmetrizer (by omega : 1 ≤ m + 1) A q I' J' e' y)
    (I : Fin m → Fin n) (hI : Function.Injective I)
    (J : Fin (m - 1) → Fin n) (hJ : Function.Injective J) (hqJ : q ∉ Set.range J)
    (e : ZMod 2) :
    parityMinorSymmetrizer hm A q I J e x = parityMinorSymmetrizer hm A q I J e y := by
  classical
  obtain ⟨τ, hτ⟩ := exists_not_mem_range_of_lt (by omega : m < n) I
  let K : Fin (m + 1) → Fin n := snocVec I τ
  have hK : Function.Injective K := snocVec_injective hI hτ
  let U (v : Fin n → R) (r : Fin n) : R :=
    if hr : r ∈ Set.range K then
      let t := Classical.choose hr
      ∑ j : Fin n,
        parityDet hm (e + deltaCol q j + (t.val : ZMod 2) + ((m : ℕ) : ZMod 2))
          (A.submatrix (K ∘ t.succAbove) (appendCol hm J j)) * v j
    else 0
  have hU_apply : ∀ (v : Fin n → R) (t : Fin (m + 1)),
      U v (K t) =
        ∑ j : Fin n,
          parityDet hm (e + deltaCol q j + (t.val : ZMod 2) + ((m : ℕ) : ZMod 2))
            (A.submatrix (K ∘ t.succAbove) (appendCol hm J j)) * v j := by
    intro v t
    have hr : K t ∈ Set.range K := ⟨t, rfl⟩
    simp only [U, hr, ↓reduceDIte]
    have ht : Classical.choose hr = t := hK (Classical.choose_spec hr)
    rw [ht]
  have hATU_entry : ∀ (v : Fin n → R) (z : Fin n),
      (Aᵀ *ᵥ U v) z =
        ∑ j : Fin n,
          parityDet (by omega : 1 ≤ m + 1) (e + deltaCol q j)
            (A.submatrix K (snocVec (appendCol hm J j) z)) * v j := by
    intro v z
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    have hsupp : ∑ r : Fin n, A r z * U v r =
        ∑ r ∈ Finset.univ.image K, A r z * U v r := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_).symm
      have hr' : r ∉ Set.range K := by simpa [Finset.mem_image] using hr
      have hU0 : U v r = 0 := dite_eq_right_iff.mpr fun h ↦ absurd h hr'
      rw [hU0, mul_zero]
    rw [hsupp, Finset.sum_image (fun a _ b _ h ↦ hK h)]
    simp_rw [hU_apply, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul]
    congr 1
    generalize hmlap1 : m - 1 = d
    have hm_eq : m = d + 1 := by omega
    subst hm_eq
    rw [parityDet_laplace_lastCol (e + deltaCol q j)
      (A.submatrix K (snocVec (appendCol hm J j) z))]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hcol : (A.submatrix K (snocVec (appendCol hm J j) z)) t (Fin.last (d + 1)) =
        A (K t) z := by
      simp [Matrix.submatrix_apply]
    have hsub : (A.submatrix K (snocVec (appendCol hm J j) z)).submatrix
        t.succAbove (Fin.last (d + 1)).succAbove =
        A.submatrix (K ∘ t.succAbove) (appendCol hm J j) := by
      ext a b
      rw [Fin.succAbove_last]
      simp [Matrix.submatrix_apply, Function.comp_apply]
    rw [hcol, hsub]
  have hATU_eq_of_repeat : ∀ z : Fin n,
      (∀ j : Fin n, j = q →
        ∃ c₁ c₂ : Fin (m + 1), c₁ ≠ c₂ ∧
          snocVec (appendCol hm J j) z c₁ = snocVec (appendCol hm J j) z c₂) →
      (Aᵀ *ᵥ U x) z = (Aᵀ *ᵥ U y) z := by
    intro z hrep
    have hrewrite : ∀ v : Fin n → R,
        (Aᵀ *ᵥ U v) z =
          parityDet (by omega : 1 ≤ m + 1) e
            (fun a k ↦ if k = (⟨m - 1, by omega⟩ : Fin m).castSucc then (A *ᵥ v) (K a)
              else A (K a) (snocVec (appendCol hm J q) z k)) := by
      intro v
      rw [hATU_entry]
      have hnodelta : ∀ j : Fin n,
          parityDet (by omega : 1 ≤ m + 1) (e + deltaCol q j)
            (A.submatrix K (snocVec (appendCol hm J j) z)) =
          parityDet (by omega : 1 ≤ m + 1) e
            (A.submatrix K (snocVec (appendCol hm J j) z)) := by
        intro j
        by_cases hjq : j = q
        · obtain ⟨c₁, c₂, hc, heq⟩ := hrep j hjq
          exact parityDet_zmod2_eq_of_eq_cols (by omega : 1 ≤ m + 1) _ hc
            (fun a ↦ by simp [Matrix.submatrix_apply, heq]) _ _
        · simp [deltaCol_of_ne hjq]
      simp_rw [hnodelta]
      let c : Fin (m + 1) := (⟨m - 1, by omega⟩ : Fin m).castSucc
      have hupd := sum_parityDet_updateCol (by omega : 1 ≤ m + 1) e Finset.univ c
        (fun j : Fin n ↦ A.submatrix K (snocVec (appendCol hm J j) z))
        (fun j₁ j₂ a k hk ↦ by
          simp only [Matrix.submatrix_apply]
          congr 1
          revert hk
          refine Fin.lastCases ?_ ?_ k
          · intro _; simp
          · intro k' hk
            simp only [snocVec_castSucc]
            have hk'ne : k' ≠ ⟨m - 1, by omega⟩ := fun h ↦ hk (congrArg Fin.castSucc h)
            have hk'_lt : k'.val < m := k'.isLt
            have hk'_ne : k'.val ≠ m - 1 := fun h ↦ hk'ne (Fin.ext h)
            obtain ⟨b, hb⟩ : ∃ b : Fin (m - 1), k' = b.castLT (by omega) :=
              ⟨⟨k'.val, by omega⟩, by ext; rfl⟩
            rw [hb, appendCol_castLT, appendCol_castLT])
        v
      rw [hupd]
      refine congrArg (parityDet (by omega : 1 ≤ m + 1) e) ?_
      ext a k
      by_cases hkc : k = c
      · simp only [hkc, ↓reduceIte, Matrix.submatrix_apply, c, snocVec_castSucc,
          appendCol_last, Matrix.mulVec, dotProduct]
      · have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty :=
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        have h1 : (if k = c then ∑ j, A.submatrix K (snocVec (appendCol hm J j) z) a c * v j
            else if hne : (Finset.univ : Finset (Fin n)).Nonempty then
              A.submatrix K (snocVec (appendCol hm J (Exists.choose hne)) z) a k
            else 0) =
            A (K a) (snocVec (appendCol hm J (Exists.choose hne_univ)) z k) := by
          split_ifs
          rfl
        have h2 : (if k = c then (A *ᵥ v) (K a) else A (K a) (snocVec (appendCol hm J q) z k)) =
            A (K a) (snocVec (appendCol hm J q) z k) :=
          ite_eq_right_iff.mpr (fun h ↦ absurd h hkc)
        rw [h1, h2]
        congr 1
        revert hkc
        refine Fin.lastCases ?_ ?_ k
        · intro _; simp
        · intro k' hkc
          simp only [snocVec_castSucc]
          have hk'ne : k' ≠ ⟨m - 1, by omega⟩ := fun h ↦ hkc (congrArg Fin.castSucc h)
          have hk'_lt : k'.val < m := k'.isLt
          have hk'_ne : k'.val ≠ m - 1 := fun h ↦ hk'ne (Fin.ext h)
          obtain ⟨b, hb⟩ : ∃ b : Fin (m - 1), k' = b.castLT (by omega) :=
            ⟨⟨k'.val, by omega⟩, by ext; rfl⟩
          rw [hb, appendCol_castLT, appendCol_castLT]
    rw [hrewrite x, hrewrite y, hxy]
  have hATU : Aᵀ *ᵥ U x = Aᵀ *ᵥ U y := by
    ext z
    by_cases hzJ : z ∈ Set.range J
    · obtain ⟨b, rfl⟩ := hzJ
      refine hATU_eq_of_repeat (J b) fun j _ ↦ ?_
      refine ⟨(b.castLT (by omega)).castSucc, Fin.last m, ?_, ?_⟩
      · intro h
        have := congrArg Fin.val h
        simp at this
        omega
      · simp [appendCol_castLT]
    · by_cases hzq : z = q
      · subst hzq
        refine hATU_eq_of_repeat z fun j hjq ↦ ?_
        refine ⟨(⟨m - 1, by omega⟩ : Fin m).castSucc, Fin.last m, ?_, ?_⟩
        · intro h
          have := congrArg Fin.val h
          simp at this
          omega
        · rw [snocVec_castSucc, snocVec_last, appendCol_last, hjq]
      · let J' : Fin m → Fin n := appendCol hm J z
        have hJ' : Function.Injective J' := appendCol_injective hm hJ hzJ
        have hqJ' : q ∉ Set.range J' := by
          rw [range_appendCol]
          simp [hqJ, Ne.symm hzq]
        have hEvalL : ∀ v : Fin n → R,
            (Aᵀ *ᵥ U v) z =
              parityMinorSymmetrizer (by omega : 1 ≤ m + 1) A q K J' (e + 1) v := by
          intro v
          rw [hATU_entry]
          simp only [parityMinorSymmetrizer, appendCol_succ]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1
          let c₁ : Fin (m + 1) := (⟨m - 1, by omega⟩ : Fin m).castSucc
          let c₂ : Fin (m + 1) := Fin.last m
          have hc : c₁ ≠ c₂ := by
            intro h
            have := congrArg Fin.val h
            simp [c₁, c₂] at this
            omega
          have hswap : (fun a k ↦
              (A.submatrix K (snocVec J' j)) a (Equiv.swap c₁ c₂ k)) =
              A.submatrix K (snocVec (appendCol hm J j) z) := by
            ext a k
            simp only [Matrix.submatrix_apply]
            congr 1
            by_cases hk1 : k = c₁
            · subst hk1
              rw [Equiv.swap_apply_left]
              simp only [c₂, snocVec_last, c₁, snocVec_castSucc, appendCol_last]
            · by_cases hk2 : k = c₂
              · subst hk2
                rw [Equiv.swap_apply_right]
                simp only [c₂, snocVec_last, c₁, snocVec_castSucc, J', appendCol_last]
              · rw [Equiv.swap_apply_of_ne_of_ne hk1 hk2]
                have hkm : k.val < m := by
                  have hlt : k.val < m + 1 := k.isLt
                  have hne : k.val ≠ m := fun h ↦ hk2 (by ext; exact h)
                  omega
                have hkm1 : k.val < m - 1 := by
                  have hne : k.val ≠ m - 1 := fun h ↦ hk1 (by ext; exact h)
                  omega
                let b : Fin (m - 1) := ⟨k.val, hkm1⟩
                have hk_eq : k = (b.castLT (by omega : b.val < m)).castSucc := by ext; rfl
                rw [hk_eq]
                simp [J', appendCol_castLT]
          rw [← hswap, parityDet_swapCols (by omega : 1 ≤ m + 1) (e + deltaCol q j)
            (A.submatrix K (snocVec J' j)) hc]
          have hpar : (e + deltaCol q j) + 1 = (e + 1) + deltaCol q j := by ring
          rw [hpar]
        rw [hEvalL x, hEvalL y, ih K hK J' hJ' hqJ' (e + 1)]
  have hUxUy : U x = U y := hAT hATU
  have hEvalLast : ∀ v : Fin n → R,
      U v (K (Fin.last m)) = parityMinorSymmetrizer hm A q I J e v := by
    intro v
    rw [hU_apply]
    simp only [parityMinorSymmetrizer]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpar : e + deltaCol q j + ((Fin.last m).val : ZMod 2) + ((m : ℕ) : ZMod 2) =
        e + deltaCol q j := by
      simp only [Fin.val_last]
      rw [add_assoc (e + deltaCol q j), CharTwo.add_self_eq_zero, add_zero]
    have hsub : A.submatrix (K ∘ (Fin.last m).succAbove) (appendCol hm J j) =
        A.submatrix I (appendCol hm J j) := by
      ext a b
      rw [Fin.succAbove_last]
      simp [Matrix.submatrix_apply, K]
    rw [hpar, hsub]
  rw [← hEvalLast x, ← hEvalLast y]
  exact congrFun hUxUy (K (Fin.last m))

/-- **Equation (3.2)**: If `n ≥ 2`, `A^T` is injective, and `A *ᵥ x = A *ᵥ y`, then
`L^e_{I, J}(x) = L^e_{I, J}(y)` for every `1 ≤ m ≤ n - 1`, every injective `I : Fin m → Fin n`,
every injective `J : Fin (m - 1) → Fin n` with `q ∉ Set.range J`, and every `e : ZMod 2`. -/
theorem parityMinorSymmetrizer_eq {n : ℕ} (hn : 2 ≤ n) {R : Type*} [NonUnitalCommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (hAT : Function.Injective Aᵀ.mulVec)
    {x y : Fin n → R} (hxy : A *ᵥ x = A *ᵥ y) (q : Fin n) :
    ∀ (d : ℕ) (hd : d ≤ n - 2) (I : Fin ((n - 1) - d) → Fin n), Function.Injective I →
      ∀ (J : Fin (((n - 1) - d) - 1) → Fin n), Function.Injective J → q ∉ Set.range J →
      ∀ (e : ZMod 2),
        parityMinorSymmetrizer (by omega : 1 ≤ (n - 1) - d) A q I J e x =
          parityMinorSymmetrizer (by omega : 1 ≤ (n - 1) - d) A q I J e y
  | 0, _, I, hI, J, hJ, hqJ, e => by
    obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
    have hm : (r + 2 - 1) - 0 = r + 1 := by omega
    rw [parityMinorSymmetrizer_congr_dim (by omega) (by omega : 1 ≤ r + 1) hm,
      parityMinorSymmetrizer_congr_dim (by omega) (by omega : 1 ≤ r + 1) hm]
    exact parityMinorSymmetrizer_eq_top A hAT hxy q
      (I ∘ Fin.cast hm.symm) (hI.comp (Fin.cast_injective _))
      (J ∘ Fin.cast (by omega))
      (by rintro ⟨c, hc⟩; exact hqJ ⟨c.cast _, hc⟩) e
  | d + 1, hd, I, hI, J, hJ, hqJ, e => by
    have hsucc : (n - 1) - d = ((n - 1) - (d + 1)) + 1 := by omega
    refine parityMinorSymmetrizer_eq_step (by omega) (by omega) A hAT hxy q
      (fun I' hI' J' hJ' hqJ' e' ↦ ?_) I hI J hJ hqJ e
    rw [parityMinorSymmetrizer_congr_dim (by omega) (by omega : 1 ≤ (n - 1) - d) hsucc.symm,
      parityMinorSymmetrizer_congr_dim (by omega) (by omega : 1 ≤ (n - 1) - d) hsucc.symm]
    exact parityMinorSymmetrizer_eq hn A hAT hxy q d (by omega)
      (I' ∘ Fin.cast hsucc) (hI'.comp (Fin.cast_injective hsucc))
      (J' ∘ Fin.cast (by omega)) (hJ'.comp (Fin.cast_injective _))
      (by rintro ⟨c, hc⟩; exact hqJ' ⟨c.cast _, hc⟩) e'

/-- **Lemma 3 (Summand separation)**: If `n ≥ 2`, `A^T` is injective, and `A *ᵥ x = A *ᵥ y`, then
`A p q * x q = A p q * y q` for all `p, q : Fin n`. -/
theorem summand_separation {n : ℕ} (hn : 2 ≤ n) {R : Type*} [NonUnitalCommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (hAT : Function.Injective Aᵀ.mulVec)
    {x y : Fin n → R} (hxy : A *ᵥ x = A *ᵥ y) (p q : Fin n) :
    A p q * x q = A p q * y q := by
  let I : Fin ((n - 1) - (n - 2)) → Fin n := fun _ ↦ p
  let J : Fin (((n - 1) - (n - 2)) - 1) → Fin n := fun c ↦ absurd c.isLt (by omega)
  have hI : Function.Injective I := fun a b _ ↦ by ext; omega
  have hJ : Function.Injective J := fun a _ ↦ absurd a.isLt (by omega)
  have hqJ : q ∉ Set.range J := by rintro ⟨c, _⟩; exact absurd c.isLt (by omega)
  have heq := parityMinorSymmetrizer_eq hn A hAT hxy q (n - 2) le_rfl I hI J hJ hqJ 1
  have hm1 : (n - 1) - (n - 2) = 1 := by omega
  rw [parityMinorSymmetrizer_congr_dim (by omega) (by omega : 1 ≤ 1) hm1,
    parityMinorSymmetrizer_congr_dim (by omega) (by omega : 1 ≤ 1) hm1] at heq
  have heval : ∀ v : Fin n → R,
      parityMinorSymmetrizer (by omega : 1 ≤ 1) A q
        (I ∘ Fin.cast hm1.symm) (J ∘ Fin.cast (by omega)) 1 v =
        A p q * v q := by
    intro v
    simp only [parityMinorSymmetrizer]
    rw [Finset.sum_eq_single q]
    · have hpar : (1 : ZMod 2) + deltaCol q q = 0 := by
        simp only [deltaCol_self]
        decide
      have hcol0 : appendCol (by omega : 1 ≤ 1) (J ∘ Fin.cast (by omega)) q 0 = q :=
        appendCol_last (by omega : 1 ≤ 1) _ q
      rw [hpar, parityDet_one_zero]
      simp only [Matrix.submatrix_apply, Function.comp_apply, I, hcol0]
    · intro j _ hjq
      have hpar : (1 : ZMod 2) + deltaCol q j = 1 := by
        simp [deltaCol_of_ne hjq]
      rw [hpar, parityDet_one_one, zero_mul]
    · intro hq
      exact absurd (Finset.mem_univ q) hq
  rw [heval x, heval y] at heq
  exact heq

/-! ### Section 4: Balanced minors and one-column separation -/

/-- Balancedness predicate `Bal_{r, s}(M)` from equation (4.1) for an ordered `k × k` matrix `M`
(`k ≥ 1`) and scalars `r, s : R`: `Δ_0(M) * r + Δ_1(M) * s = Δ_0(M) * s + Δ_1(M) * r`. -/
def Bal {R : Type*} [NonUnitalCommSemiring R] {k : ℕ} (hk : 1 ≤ k) (r s : R)
    (M : Matrix (Fin k) (Fin k) R) : Prop :=
  parityDet hk 0 M * r + parityDet hk 1 M * s =
    parityDet hk 0 M * s + parityDet hk 1 M * r

@[simp]
theorem bal_iff {R : Type*} [NonUnitalCommSemiring R] {k : ℕ} (hk : 1 ≤ k) (r s : R)
    (M : Matrix (Fin k) (Fin k) R) :
    Bal hk r s M ↔
      parityDet hk 0 M * r + parityDet hk 1 M * s =
        parityDet hk 0 M * s + parityDet hk 1 M * r :=
  Iff.rfl

private theorem bal_congr_dim {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (h : k₁ = k₂)
    {R : Type*} [NonUnitalCommSemiring R] (r s : R) (M : Matrix (Fin k₁) (Fin k₁) R) :
    Bal hk₁ r s M ↔ Bal hk₂ r s (M.submatrix (Fin.cast h.symm) (Fin.cast h.symm)) := by
  subst h
  rfl

private theorem bal_of_parityDet_eq {R : Type*} [NonUnitalCommSemiring R] {k : ℕ} (hk : 1 ≤ k)
    (r s : R) (M : Matrix (Fin k) (Fin k) R)
    (h : parityDet hk 0 M = parityDet hk 1 M) : Bal hk r s M := by
  rw [bal_iff, h, add_comm]

/-- Full-size (`m = n`) ordered minors satisfy `Bal_{r, s}` when `A i q * r = A i q * s` for
all `i`. -/
private theorem bal_full_minor {n : ℕ} (hn : 1 ≤ n) {R : Type*} [NonUnitalCommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (q : Fin n) {r s : R}
    (hcol : ∀ i : Fin n, A i q * r = A i q * s)
    (I J : Fin n → Fin n) (hJ : Function.Injective J) :
    Bal hn r s (A.submatrix I J) := by
  have hJ_surj : Function.Surjective J :=
    (Fintype.bijective_iff_injective_and_card J).mpr ⟨hJ, rfl⟩ |>.2
  obtain ⟨c₀, hc₀⟩ := hJ_surj q
  have hparity_eq : ∀ e : ZMod 2,
      parityDet hn e (A.submatrix I J) * r = parityDet hn e (A.submatrix I J) * s := by
    intro e
    change (∑ π : Equiv.Perm (Fin n) with permParity π = e,
      finNonemptyProd hn fun i ↦ (A.submatrix I J) i (π i)) * r =
      (∑ π : Equiv.Perm (Fin n) with permParity π = e,
        finNonemptyProd hn fun i ↦ (A.submatrix I J) i (π i)) * s
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    let p : Fin n := π⁻¹ c₀
    have hJp : J (π p) = q := by
      simp [p, Equiv.apply_symm_apply, hc₀]
    rw [finNonemptyProd_mul_right hn r p, finNonemptyProd_mul_right hn s p]
    refine finNonemptyProd_congr hn fun i ↦ ?_
    by_cases hip : i = p
    · subst hip
      simp only [Function.update_self, Matrix.submatrix_apply, hJp]
      exact hcol (I p)
    · simp [Function.update_of_ne hip]
  rw [bal_iff, hparity_eq 0, hparity_eq 1]

/-- Downward descent of `Bal_{r, s}` from ordered minors of size `k + 2` to size `k + 1`
(equations 4.3–4.4). -/
private theorem bal_descent {n k : ℕ} (hkn : k + 2 ≤ n) {R : Type*} [NonUnitalCommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (hAT : Function.Injective Aᵀ.mulVec) {r s : R}
    (ih : ∀ (I' J' : Fin (k + 2) → Fin n),
      Function.Injective I' → Function.Injective J' →
      Bal (by omega : 1 ≤ k + 2) r s (A.submatrix I' J'))
    (I J : Fin (k + 1) → Fin n) (hI : Function.Injective I) (hJ : Function.Injective J) :
    Bal (by omega : 1 ≤ k + 1) r s (A.submatrix I J) := by
  classical
  obtain ⟨σ, hσ⟩ := exists_not_mem_range_of_lt (by omega : k + 1 < n) I
  let K : Fin (k + 2) → Fin n := snocVec I σ
  have hK : Function.Injective K := snocVec_injective hI hσ
  let C (t : Fin (k + 2)) (e : ZMod 2) : R :=
    parityDet (by omega : 1 ≤ k + 1)
      (e + (t.val : ZMod 2) + ((k + 1 : ℕ) : ZMod 2))
      (A.submatrix (K ∘ t.succAbove) J)
  let u (i : Fin n) : R :=
    if hi : i ∈ Set.range K then
      let t := Classical.choose hi
      C t 0 * r + C t 1 * s
    else 0
  let v (i : Fin n) : R :=
    if hi : i ∈ Set.range K then
      let t := Classical.choose hi
      C t 0 * s + C t 1 * r
    else 0
  have hu_apply : ∀ t : Fin (k + 2), u (K t) = C t 0 * r + C t 1 * s := by
    intro t
    have hi : K t ∈ Set.range K := ⟨t, rfl⟩
    simp only [u, hi, ↓reduceDIte]
    have ht : Classical.choose hi = t := hK (Classical.choose_spec hi)
    rw [ht]
  have hv_apply : ∀ t : Fin (k + 2), v (K t) = C t 0 * s + C t 1 * r := by
    intro t
    have hi : K t ∈ Set.range K := ⟨t, rfl⟩
    simp only [v, hi, ↓reduceDIte]
    have ht : Classical.choose hi = t := hK (Classical.choose_spec hi)
    rw [ht]
  have hlap_eq : ∀ (l : Fin n) (e : ZMod 2),
      (∑ t : Fin (k + 2), A (K t) l * C t e) =
        parityDet (by omega : 1 ≤ k + 2) e (A.submatrix K (snocVec J l)) := by
    intro l e
    rw [parityDet_laplace_lastCol e (A.submatrix K (snocVec J l))]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hcol : (A.submatrix K (snocVec J l)) t (Fin.last (k + 1)) = A (K t) l := by
      simp [Matrix.submatrix_apply]
    have hsub : (A.submatrix K (snocVec J l)).submatrix
        t.succAbove (Fin.last (k + 1)).succAbove =
        A.submatrix (K ∘ t.succAbove) J := by
      ext a b
      rw [Fin.succAbove_last]
      simp [Matrix.submatrix_apply, Function.comp_apply]
    rw [hcol, hsub]
  have hATu_eq_ATv : Aᵀ *ᵥ u = Aᵀ *ᵥ v := by
    ext l
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    have hsupp_u : ∑ i : Fin n, A i l * u i = ∑ i ∈ Finset.univ.image K, A i l * u i := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
      have hi' : i ∉ Set.range K := by simpa [Finset.mem_image] using hi
      have hu0 : u i = 0 := dite_eq_right_iff.mpr fun h ↦ absurd h hi'
      rw [hu0, mul_zero]
    have hsupp_v : ∑ i : Fin n, A i l * v i = ∑ i ∈ Finset.univ.image K, A i l * v i := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
      have hi' : i ∉ Set.range K := by simpa [Finset.mem_image] using hi
      have hv0 : v i = 0 := dite_eq_right_iff.mpr fun h ↦ absurd h hi'
      rw [hv0, mul_zero]
    rw [hsupp_u, hsupp_v, Finset.sum_image (fun a _ b _ h ↦ hK h),
      Finset.sum_image (fun a _ b _ h ↦ hK h)]
    simp_rw [hu_apply, hv_apply, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul,
      hlap_eq]
    rw [← bal_iff]
    by_cases hlJ : l ∈ Set.range J
    · obtain ⟨b, rfl⟩ := hlJ
      refine bal_of_parityDet_eq (by omega : 1 ≤ k + 2) r s _ ?_
      refine parityDet_eq_of_eq_cols (by omega : 1 ≤ k + 2) _ (c₁ := b.castSucc)
        (c₂ := Fin.last (k + 1)) ?_ (fun a ↦ by simp [Matrix.submatrix_apply])
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    · exact ih K (snocVec J l) hK (snocVec_injective hJ hlJ)
  have huv : u = v := hAT hATu_eq_ATv
  have hσ_eq := congrFun huv σ
  have hσK : K (Fin.last (k + 1)) = σ := by simp [K]
  rw [← hσK, hu_apply, hv_apply] at hσ_eq
  have hC0 : C (Fin.last (k + 1)) 0 = parityDet (by omega : 1 ≤ k + 1) 0 (A.submatrix I J) := by
    dsimp only [C]
    have hpar : (0 : ZMod 2) + ((Fin.last (k + 1)).val : ZMod 2) +
        ((k + 1 : ℕ) : ZMod 2) = 0 := by
      simp only [Fin.val_last]
      rw [zero_add, CharTwo.add_self_eq_zero]
    have hsub : A.submatrix (K ∘ (Fin.last (k + 1)).succAbove) J = A.submatrix I J := by
      ext a b
      rw [Fin.succAbove_last]
      simp [Matrix.submatrix_apply, K]
    rw [hpar, hsub]
  have hC1 : C (Fin.last (k + 1)) 1 = parityDet (by omega : 1 ≤ k + 1) 1 (A.submatrix I J) := by
    dsimp only [C]
    have hpar : (1 : ZMod 2) + ((Fin.last (k + 1)).val : ZMod 2) +
        ((k + 1 : ℕ) : ZMod 2) = 1 := by
      simp only [Fin.val_last]
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    have hsub : A.submatrix (K ∘ (Fin.last (k + 1)).succAbove) J = A.submatrix I J := by
      ext a b
      rw [Fin.succAbove_last]
      simp [Matrix.submatrix_apply, K]
    rw [hpar, hsub]
  rw [bal_iff, ← hC0, ← hC1]
  exact hσ_eq

/-- Downward induction proving `Bal_{r, s}` for all ordered minors of size `n - d` (`d ≤ n - 1`). -/
private theorem bal_minor_desc {n : ℕ} (hn : 2 ≤ n) {R : Type*} [NonUnitalCommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (hAT : Function.Injective Aᵀ.mulVec)
    (q : Fin n) {r s : R} (hcol : ∀ i : Fin n, A i q * r = A i q * s) :
    ∀ (d : ℕ) (hd : d ≤ n - 1) (I J : Fin (n - d) → Fin n),
      Function.Injective I → Function.Injective J →
      Bal (by omega : 1 ≤ n - d) r s (A.submatrix I J)
  | 0, _, I, J, hI, hJ => by
    have hm0 : n - 0 = n := Nat.sub_zero n
    rw [bal_congr_dim (by omega) (by omega : 1 ≤ n) hm0]
    exact bal_full_minor (by omega) A q hcol (I ∘ Fin.cast hm0.symm) (J ∘ Fin.cast hm0.symm)
      (hJ.comp (Fin.cast_injective _))
  | d + 1, hd, I, J, hI, hJ => by
    obtain ⟨k, hk⟩ : ∃ k, n - (d + 1) = k + 1 := ⟨n - (d + 1) - 1, by omega⟩
    have hk2 : n - d = k + 2 := by omega
    rw [bal_congr_dim (by omega) (by omega : 1 ≤ k + 1) hk]
    refine bal_descent (by omega : k + 2 ≤ n) A hAT
      (fun I' J' hI' hJ' ↦ ?_) (I ∘ Fin.cast hk.symm) (J ∘ Fin.cast hk.symm)
      (hI.comp (Fin.cast_injective _)) (hJ.comp (Fin.cast_injective _))
    rw [bal_congr_dim (by omega) (by omega : 1 ≤ n - d) hk2.symm]
    exact bal_minor_desc hn A hAT q hcol d (by omega)
      (I' ∘ Fin.cast hk2) (J' ∘ Fin.cast hk2)
      (hI'.comp (Fin.cast_injective _)) (hJ'.comp (Fin.cast_injective _))

/-- **Lemma 5 (One-column separation)**: If `n ≥ 2`, `A^T` is injective, and
`A i q * r = A i q * s` for all `i : Fin n`, then `r = s`. -/
theorem one_column_separation {n : ℕ} (hn : 2 ≤ n) {R : Type*} [NonUnitalCommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (hAT : Function.Injective Aᵀ.mulVec)
    (q : Fin n) {r s : R} (hcol : ∀ i : Fin n, A i q * r = A i q * s) :
    r = s := by
  classical
  have hentry : ∀ i j : Fin n, A i j * r = A i j * s := by
    intro i j
    let I : Fin (n - (n - 1)) → Fin n := fun _ ↦ i
    let J : Fin (n - (n - 1)) → Fin n := fun _ ↦ j
    have hI : Function.Injective I := fun a b _ ↦ by ext; omega
    have hJ : Function.Injective J := fun a b _ ↦ by ext; omega
    have hbal := bal_minor_desc hn A hAT q hcol (n - 1) le_rfl I J hI hJ
    have hm1 : n - (n - 1) = 1 := by omega
    rw [bal_congr_dim (by omega) (by omega : 1 ≤ 1) hm1] at hbal
    simp only [bal_iff, parityDet_one_zero, parityDet_one_one, zero_mul, add_zero,
      Matrix.submatrix_apply, I, J] at hbal
    exact hbal
  let i₀ : Fin n := ⟨0, by omega⟩
  let u' : Fin n → R := Pi.single i₀ r
  let v' : Fin n → R := Pi.single i₀ s
  have hAT_eq : Aᵀ *ᵥ u' = Aᵀ *ᵥ v' := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, u', v']
    rw [Finset.sum_eq_single i₀, Finset.sum_eq_single i₀]
    · simp only [Pi.single_eq_same]
      exact hentry i₀ j
    · intro k _ hki
      simp [Pi.single_eq_of_ne hki]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
    · intro k _ hki
      simp [Pi.single_eq_of_ne hki]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  have huv' : u' = v' := hAT hAT_eq
  have h0 := congrFun huv' i₀
  simpa [u', v'] using h0

end Papers.arxiv_2608_16205
