module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janina Reuter, "Computing the Determinant
   via the Generalized Euclidean Algorithm", arXiv:2608.21932, https://arxiv.org/abs/2608.21932.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21932.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Euclidean Algorithm and Determinant Volume Tracking

Formalizes Algorithm 1 (`alg:fasteuclidean`, §1.2), Lemma 4 (`lem:absolute_value_of_det`, §2.2),
Corollary 2 (`obs:abs_det`, §2.2), Corollary 3 (`obs:same_sign_dets`, §2.2), and the parallelepiped
volume recursion (§1, §2) from Janina Reuter, "Computing the Determinant via the Generalized
Euclidean Algorithm" (`arXiv:2608.21932`).

## Main definitions

* `listGcd`, `bezoutList`: multi-integer extended Euclidean algorithm producing Bezout multipliers.
* `GEAState`, `GEAOutput`: state and output of Algorithm 1 (`alg:fasteuclidean`).
* `generalizedEuclidStep`, `generalizedEuclidLoop`, `generalizedEuclid`: executable
  implementation of Algorithm 1 (with modulo-1 coordinate reduction maintaining `‖X‖_∞ ≤ 1`).

## Main results

* `det_updateCol_of_mulVec_coords`, `det_eq_mul_prod_of_subspace_trace`: general Cramer-rule
  determinant identity (Lemma 4, `lem:absolute_value_of_det`) for any execution trace satisfying
  the Algorithm 1 subspace and coordinate invariants.
* `generalizedEuclid_colLattice_eq`, `generalizedEuclid_det_ne_zero`: correctness of Algorithm 1
  as a lattice basis algorithm (`ℒ(S) = ℒ(B ∪ C)` and linearly independent columns, Theorem 1).
* `generalizedEuclid_det_eq_mul_prod`: Lemma 4 for the executable Algorithm 1
  (`det B = det S · ∏ z_i`).
* `generalizedEuclid_abs_det_eq_prod`: Corollary 2 (`obs:abs_det`, `|det B| = ∏ z_i` when
  `ℒ(B ∪ C) = ℤ^d`).
* `generalizedEuclid_sign_det_eq`: Corollary 3 (`obs:same_sign_dets`, `sgn(det B) = sgn(det S)`).
* `generalizedEuclid_infNorm_le`: entry bound `‖S‖_∞ ≤ d · ‖B‖_∞` from modulo-1 reduction.
* `volume_parallelepiped_step`, `generalizedEuclid_volume_parallelepiped_eq_prod`: geometric
  parallelepiped volume tracking `vol(Π(B^{(i)})) · z_i = vol(Π(B^{(i-1)}))` (§1, §2).
-/

public section

namespace Papers.arxiv_2608_21932

open Matrix Finset
open scoped BigOperators

/-! ### Multi-Integer Extended Euclidean Algorithm -/

/-- Greatest common divisor of a list of integers (as a natural number). -/
@[expose] def listGcd : List ℤ → ℕ
  | [] => 0
  | a :: as => Nat.gcd a.natAbs (listGcd as)

/-- Dot product of two integer lists. -/
@[expose] def dotList : List ℤ → List ℤ → ℤ
  | [], _ => 0
  | _, [] => 0
  | c :: cs, a :: as => c * a + dotList cs as

/-- Multi-integer extended Euclidean algorithm returning Bezout multipliers whose dot product with
`L` equals `listGcd L`. -/
@[expose] def bezoutList : List ℤ → List ℤ
  | [] => []
  | a :: as =>
    let g : ℤ := (listGcd as : ℤ)
    let u : ℤ := Int.gcdA a g
    let v : ℤ := Int.gcdB a g
    u :: (bezoutList as).map (fun c ↦ v * c)

/-- Length preservation for `bezoutList`. -/
theorem bezoutList_length (L : List ℤ) : (bezoutList L).length = L.length := by
  induction L with
  | nil => rfl
  | cons a as ih => simp [bezoutList, ih]

/-- Scaling the left list scales `dotList`. -/
theorem dotList_map_mul (v : ℤ) (cs as : List ℤ) :
    dotList (cs.map (fun c ↦ v * c)) as = v * dotList cs as := by
  induction cs generalizing as with
  | nil => simp [dotList]
  | cons c cs ih =>
    cases as with
    | nil => simp [dotList]
    | cons a as =>
      simp only [List.map_cons, dotList, ih as]
      ring

/-- Correctness of the multi-integer extended Euclidean algorithm:
`dotList (bezoutList L) L = listGcd L`. -/
theorem dotList_bezoutList (L : List ℤ) : dotList (bezoutList L) L = (listGcd L : ℤ) := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [bezoutList, dotList, dotList_map_mul, ih, listGcd]
    have hgcd := Int.gcd_eq_gcd_ab a (listGcd as : ℤ)
    have hnat : Int.gcd a (listGcd as : ℤ) = Nat.gcd a.natAbs (listGcd as) := by
      simp [Int.gcd]
    rw [← hnat, hgcd]
    ring

/-- Every element of `L` is divisible by `listGcd L`. -/
theorem listGcd_dvd_of_mem {L : List ℤ} {a : ℤ} (ha : a ∈ L) : listGcd L ∣ a.natAbs := by
  induction L with
  | nil => cases ha
  | cons b bs ih =>
    simp only [List.mem_cons] at ha
    rcases ha with rfl | hbs
    · exact Nat.gcd_dvd_left _ _
    · exact (Nat.gcd_dvd_right _ _).trans (ih hbs)

/-! ### Row Denominator LCM and Coprimality -/

/-- Least common multiple of denominators in coordinate `r` across a list of rational coordinate
vectors. -/
@[expose] def rowDenLcmList {d : ℕ} (r : Fin d) (cols : List ((Fin d → ℤ) × (Fin d → ℚ))) : ℕ :=
  cols.foldl (fun acc p ↦ Nat.lcm acc (p.2 r).den) 1

private theorem foldl_lcm_pos {α : Type*} (f : α → ℕ) (hf : ∀ x, 0 < f x) (init : ℕ)
    (hinit : 0 < init) (L : List α) : 0 < L.foldl (fun acc x ↦ Nat.lcm acc (f x)) init := by
  induction L generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
    exact ih (Nat.lcm init (f x)) (Nat.lcm_pos hinit (hf x))

private theorem dvd_foldl_lcm_of_dvd {α : Type*} (f : α → ℕ) (init k : ℕ) (h : k ∣ init)
    (L : List α) : k ∣ L.foldl (fun acc x ↦ Nat.lcm acc (f x)) init := by
  induction L generalizing init with
  | nil => exact h
  | cons x xs ih => exact ih (Nat.lcm init (f x)) (h.trans (Nat.dvd_lcm_left init (f x)))

private theorem dvd_foldl_lcm_of_mem {α : Type*} (f : α → ℕ) (init : ℕ) (L : List α)
    {x : α} (hx : x ∈ L) : f x ∣ L.foldl (fun acc y ↦ Nat.lcm acc (f y)) init := by
  induction L generalizing init with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hys
    · exact dvd_foldl_lcm_of_dvd f (Nat.lcm init (f x)) (f x) (Nat.dvd_lcm_right init (f x)) ys
    · exact ih (Nat.lcm init (f y)) hys

private theorem foldl_lcm_dvd {α : Type*} (f : α → ℕ) (init m : ℕ) (L : List α)
    (hinit : init ∣ m) (hL : ∀ x ∈ L, f x ∣ m) :
    L.foldl (fun acc x ↦ Nat.lcm acc (f x)) init ∣ m := by
  induction L generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
    refine ih (Nat.lcm init (f x)) (Nat.lcm_dvd hinit (hL x (by simp))) ?_
    intro y hy
    exact hL y (by simp [hy])

/-- `rowDenLcmList r cols` is always strictly positive (`z_i ≥ 1`, `main.tex:444`). -/
theorem rowDenLcmList_pos {d : ℕ} (r : Fin d) (cols : List ((Fin d → ℤ) × (Fin d → ℚ))) :
    0 < rowDenLcmList r cols := by
  unfold rowDenLcmList
  exact foldl_lcm_pos (fun p ↦ (p.2 r).den) (fun p ↦ (p.2 r).pos) 1 one_pos cols

/-- Every denominator in row `r` divides `rowDenLcmList r cols`. -/
theorem den_dvd_rowDenLcmList {d : ℕ} (r : Fin d) {cols : List ((Fin d → ℤ) × (Fin d → ℚ))}
    {p : (Fin d → ℤ) × (Fin d → ℚ)} (hp : p ∈ cols) :
    (p.2 r).den ∣ rowDenLcmList r cols := by
  unfold rowDenLcmList
  exact dvd_foldl_lcm_of_mem (fun q ↦ (q.2 r).den) 1 cols hp

/-- Integer translate numerator `y_c = z · x_{r, c}` for a rational entry `x_{r, c}` whose
denominator divides `z` (Algorithm 1, lines 6–7). -/
@[expose] def translateNum (z : ℕ) (q : ℚ) : ℤ :=
  q.num * ((z / q.den : ℕ) : ℤ)

/-- `translateNum z q / z = q` whenever `q.den ∣ z` and `0 < z`. -/
theorem translateNum_div_eq {z : ℕ} (hz : 0 < z) {q : ℚ} (hdvd : q.den ∣ z) :
    (translateNum z q : ℚ) / (z : ℚ) = q := by
  have hz0 : (z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hz.ne'
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmul : ((z / q.den : ℕ) : ℚ) * (q.den : ℚ) = (z : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  simp only [translateNum, Int.cast_mul, Int.cast_natCast]
  conv_rhs => rw [← Rat.num_div_den q]
  field_simp [hz0, hden0]
  rw [mul_assoc, hmul]

/-- The gcd of `z = rowDenLcmList r cols` and all translate numbers `y_c = translateNum z (p.2 r)`
equals `1`, guaranteeing that the extended Euclidean algorithm reaches the `1/z` translate. -/
theorem listGcd_rowDenLcmList_eq_one {d : ℕ} (r : Fin d)
    (cols : List ((Fin d → ℤ) × (Fin d → ℚ))) :
    listGcd ((rowDenLcmList r cols : ℤ) :: cols.map (fun p ↦ translateNum (rowDenLcmList r cols)
      (p.2 r))) = 1 := by
  set z := rowDenLcmList r cols
  set g := listGcd ((z : ℤ) :: cols.map (fun p ↦ translateNum z (p.2 r)))
  have hzpos : 0 < z := rowDenLcmList_pos r cols
  have hgz : g ∣ z := by
    have h : g ∣ (z : ℤ).natAbs := listGcd_dvd_of_mem List.mem_cons_self
    simpa [Int.natAbs_natCast] using h
  have hgne0 : g ≠ 0 := fun h0 ↦ by
    rw [h0, zero_dvd_iff] at hgz
    omega
  by_contra hgne1
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hgne1
  have hpz : p ∣ z := hpg.trans hgz
  have hdvd_div : ∀ c ∈ cols, (c.2 r).den ∣ z / p := by
    intro c hc
    have hcdvd : (c.2 r).den ∣ z := den_dvd_rowDenLcmList r hc
    have hpc : p ∣ (translateNum z (c.2 r)).natAbs := by
      refine hpg.trans (listGcd_dvd_of_mem ?_)
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem hc)
    simp only [translateNum, Int.natAbs_mul, Int.natAbs_natCast] at hpc
    have hp_quot : p ∣ z / (c.2 r).den := by
      rcases hp.dvd_mul.mp hpc with hnum | hq
      · have hndvd : ¬ p ∣ (c.2 r).den := fun hden ↦
          hp.not_dvd_one ((c.2 r).reduced.gcd_eq_one ▸ Nat.dvd_gcd hnum hden)
        have hmul : (c.2 r).den * (z / (c.2 r).den) = z := Nat.mul_div_cancel' hcdvd
        rw [← hmul] at hpz
        exact (hp.dvd_mul.mp hpz).resolve_left hndvd
      · exact hq
    obtain ⟨k, hk⟩ := hp_quot
    have hzeq : z = p * ((c.2 r).den * k) := by
      calc z = (c.2 r).den * (z / (c.2 r).den) := (Nat.mul_div_cancel' hcdvd).symm
        _ = (c.2 r).den * (p * k) := by rw [hk]
        _ = p * ((c.2 r).den * k) := by ring
    exact ⟨k, by rw [hzeq, Nat.mul_div_cancel_left _ hp.pos]⟩
  have hzdvd : z ∣ z / p := by
    dsimp only [z, rowDenLcmList]
    exact foldl_lcm_dvd (fun c ↦ (c.2 r).den) 1 (z / p) cols (one_dvd _) hdvd_div
  have hdiv_pos : 0 < z / p := Nat.div_pos (Nat.le_of_dvd hzpos hpz) hp.pos
  have hle : z ≤ z / p := Nat.le_of_dvd hdiv_pos hzdvd
  have hlt : z / p < z := Nat.div_lt_self hzpos hp.one_lt
  omega

/-! ### General Lemma 4 (`lem:absolute_value_of_det`) via Cramer's Rule -/

/-- **One-step Cramer determinant relation** (§2.2, `main.tex:435-445`):
if `B^{(i-1)} x = s` over `ℚ` with `x_r = 1 / z` (`z ≥ 1`), then
`det(B^{(i-1)}) = z · det(B^{(i-1)}.updateCol r s)`. -/
theorem det_eq_mul_det_updateCol_of_mulVec_coord {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ) (r : Fin d) (s : Fin d → ℤ) (x : Fin d → ℚ)
    (z : ℕ) (hz : 0 < z)
    (hMx : (M.map (Int.cast : ℤ → ℚ)) *ᵥ x = fun k ↦ (s k : ℚ))
    (hxr : x r = (z : ℚ)⁻¹) :
    M.det = (z : ℤ) * (M.updateCol r s).det := by
  let MQ : Matrix (Fin d) (Fin d) ℚ := M.map (Int.cast : ℤ → ℚ)
  have hdetM : MQ.det = (M.det : ℚ) := by
    simpa [MQ] using (RingHom.map_det (Int.castRingHom ℚ) M).symm
  have hdetU : (MQ.updateCol r (fun k ↦ (s k : ℚ))).det = ((M.updateCol r s).det : ℚ) := by
    have hupd : MQ.updateCol r (fun k ↦ (s k : ℚ)) =
        (M.updateCol r s).map (Int.cast : ℤ → ℚ) := by
      ext i j
      by_cases hj : j = r
      · subst hj; simp [MQ, Matrix.updateCol_self]
      · simp [MQ, Matrix.updateCol_ne hj]
    rw [hupd]
    simpa using (RingHom.map_det (Int.castRingHom ℚ) (M.updateCol r s)).symm
  have hsum : (fun k ↦ (s k : ℚ)) = fun k ↦ ∑ j : Fin d, x j • MQ k j := by
    funext k
    have hk := congrFun hMx k
    simpa [MQ, Matrix.mulVec, dotProduct, mul_comm, smul_eq_mul] using hk.symm
  have hcramer : (MQ.updateCol r (fun k ↦ (s k : ℚ))).det = x r * MQ.det := by
    rw [hsum]
    simpa [smul_eq_mul] using Matrix.det_updateCol_sum MQ r x
  rw [hdetU, hdetM, hxr] at hcramer
  have hz0 : (z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hz.ne'
  have hq : (M.det : ℚ) = (z : ℚ) * ((M.updateCol r s).det : ℚ) := by
    rw [hcramer, ← mul_assoc, mul_inv_cancel₀ hz0, one_mul]
  exact_mod_cast hq

/-- Intermediate matrix `B^{(k)}` along a column-replacement sequence `(p, s)` where the first `k`
columns `p 0, ..., p (k-1)` of `B` have been replaced by `s 0, ..., s (k-1)` (`main.tex:426`). -/
@[expose] def intermediateMatrix {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ)
    (p : Fin d ≃ Fin d) (s : Fin d → Fin d → ℤ) (k : ℕ) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j ↦ if (p.symm j).val < k then s (p.symm j) i else B i j

/-- `B^{(0)} = B` (`main.tex:426`). -/
theorem intermediateMatrix_zero {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ)
    (p : Fin d ≃ Fin d) (s : Fin d → Fin d → ℤ) :
    intermediateMatrix B p s 0 = B := by
  ext i j
  simp [intermediateMatrix]

/-- `B^{(d)} = S`, the matrix whose column `p k` is `s k` (`main.tex:426`). -/
theorem intermediateMatrix_full {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ)
    (p : Fin d ≃ Fin d) (s : Fin d → Fin d → ℤ) :
    intermediateMatrix B p s d = Matrix.of (fun i j ↦ s (p.symm j) i) := by
  ext i j
  simp [intermediateMatrix]

/-- `B^{(k+1)} = B^{(k)}.updateCol (p k) (s k)` for `k < d`. -/
theorem intermediateMatrix_succ {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ)
    (p : Fin d ≃ Fin d) (s : Fin d → Fin d → ℤ) (k : Fin d) :
    intermediateMatrix B p s (k.val + 1) =
      (intermediateMatrix B p s k.val).updateCol (p k) (s k) := by
  ext i j
  by_cases hj : j = p k
  · subst hj
    simp [intermediateMatrix, Matrix.updateCol_self]
  · have hne : p.symm j ≠ k := fun h ↦ hj (by rw [← h, Equiv.apply_symm_apply])
    have hlt : p.symm j ≤ k ↔ p.symm j < k :=
      le_iff_lt_or_eq.trans ⟨fun h ↦ h.resolve_right hne, Or.inl⟩
    simp [intermediateMatrix, Matrix.updateCol_ne hj, hlt]

/-- **Lemma 4 (`lem:absolute_value_of_det`, general trace form, §2.2 `main.tex:443-449`)**:
for any nonsingular `B ∈ ℤ^{d × d}`, column ordering `p : Fin d ≃ Fin d`, vectors `s_k ∈ ℤ^d`,
coordinate vectors `x_k ∈ ℚ^d` with `B x_k = s_k`, vanishing on previously processed columns
(`(p.symm j).val < k → x_k j = 0`), and pivot coordinate `x_k (p k) = 1 / z_k` (`z_k ≥ 1`),
every step satisfies `det(B^{(k)}) = z_k · det(B^{(k+1)})` and
`det(B) = det(S) · ∏_{k} z_k`. -/
theorem lemma_absolute_value_of_det_general {d : ℕ}
    (B : Matrix (Fin d) (Fin d) ℤ) (p : Fin d ≃ Fin d)
    (s : Fin d → Fin d → ℤ) (x : Fin d → Fin d → ℚ) (z : Fin d → ℕ)
    (hz : ∀ k : Fin d, 0 < z k)
    (hBx : ∀ k : Fin d, (B.map (Int.cast : ℤ → ℚ)) *ᵥ x k = fun i ↦ (s k i : ℚ))
    (hzero : ∀ (k j : Fin d), (p.symm j).val < k.val → x k j = 0)
    (hpivot : ∀ k : Fin d, x k (p k) = (z k : ℚ)⁻¹) :
    (∀ k : Fin d,
      (intermediateMatrix B p s k.val).det =
        (z k : ℤ) * (intermediateMatrix B p s (k.val + 1)).det) ∧
    B.det = (intermediateMatrix B p s d).det * ∏ k : Fin d, (z k : ℤ) := by
  have hstep : ∀ k : Fin d,
      (intermediateMatrix B p s k.val).det =
        (z k : ℤ) * (intermediateMatrix B p s (k.val + 1)).det := by
    intro k
    rw [intermediateMatrix_succ]
    refine det_eq_mul_det_updateCol_of_mulVec_coord _ (p k) (s k) (x k) (z k) (hz k) ?_ (hpivot k)
    rw [← hBx k]
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, intermediateMatrix, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hlt : (p.symm j).val < k.val
    · rw [hzero k j hlt]; simp
    · simp [hlt]
  refine ⟨hstep, ?_⟩
  have hind : ∀ n : ℕ, (hn : n ≤ d) →
      B.det = (intermediateMatrix B p s n).det *
        ∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.val < n), (z k : ℤ) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp [intermediateMatrix_zero]
    | succ m ih =>
      intro hm
      have hmlt : m < d := Nat.lt_of_succ_le hm
      let km : Fin d := ⟨m, hmlt⟩
      have hprev := ih (Nat.le_of_succ_le hm)
      have hstepm := hstep km
      have hfilt : Finset.univ.filter (fun k : Fin d ↦ k.val < m + 1) =
          insert km (Finset.univ.filter (fun k : Fin d ↦ k.val < m)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, km]
        omega
      have hnotmem : km ∉ Finset.univ.filter (fun k : Fin d ↦ k.val < m) := by
        simp [km]
      rw [hfilt, Finset.prod_insert hnotmem, hprev, hstepm]
      ring
  have hfull := hind d le_rfl
  have hfiltAll : Finset.univ.filter (fun k : Fin d ↦ k.val < d) = Finset.univ := by
    ext k; simp
  rw [hfiltAll] at hfull
  exact hfull

/-! ### Executable Algorithm 1 (`alg:fasteuclidean`) -/

/-- Weighted integer linear combination of a list of vectors in `ℤ^d`. -/
@[expose] def linCombVec {d : ℕ} : List ℤ → List (Fin d → ℤ) → (Fin d → ℤ)
  | [], _ => 0
  | _, [] => 0
  | c :: cs, v :: vs => c • v + linCombVec cs vs

/-- Weighted rational linear combination of a list of vectors in `ℚ^d`. -/
@[expose] def linCombVecQ {d : ℕ} : List ℤ → List (Fin d → ℚ) → (Fin d → ℚ)
  | [], _ => 0
  | _, [] => 0
  | c :: cs, v :: vs => (c : ℚ) • v + linCombVecQ cs vs

/-- `B *ᵥ linCombVecQ cs xs = linCombVec cs vs` whenever `B *ᵥ x = v` entrywise. -/
private theorem mulVec_linCombVecQ {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ)
    (cs : List ℤ) (cols : List ((Fin d → ℤ) × (Fin d → ℚ)))
    (hinv : ∀ p ∈ cols, (B.map (Int.cast : ℤ → ℚ)) *ᵥ p.2 = fun i ↦ (p.1 i : ℚ)) :
    (B.map (Int.cast : ℤ → ℚ)) *ᵥ linCombVecQ cs (cols.map Prod.snd) =
      fun i ↦ (linCombVec cs (cols.map Prod.fst) i : ℚ) := by
  induction cs generalizing cols with
  | nil =>
    ext i; simp [linCombVecQ, linCombVec]
  | cons c cs ih =>
    cases cols with
    | nil =>
      ext i; simp [linCombVecQ, linCombVec]
    | cons p ps =>
      simp only [List.map_cons, linCombVecQ, linCombVec, Matrix.mulVec_add, Matrix.mulVec_smul]
      have hp := hinv p (by simp)
      have hps := ih ps (fun q hq ↦ hinv q (by simp [hq]))
      rw [hp, hps]
      ext i
      simp

/-- Coordinate `j` of `linCombVecQ cs (cols.map Prod.snd)` equals `∑ c_t * x_t j`. -/
private theorem linCombVecQ_apply_eq_div {d : ℕ} (r : Fin d) (z : ℕ) (hz : 0 < z)
    (cs : List ℤ) (cols : List ((Fin d → ℤ) × (Fin d → ℚ)))
    (hdvd : ∀ p ∈ cols, (p.2 r).den ∣ z) :
    linCombVecQ cs (cols.map Prod.snd) r =
      (dotList cs (cols.map fun p ↦ translateNum z (p.2 r)) : ℚ) / (z : ℚ) := by
  induction cs generalizing cols with
  | nil => simp [linCombVecQ, dotList]
  | cons c cs ih =>
    cases cols with
    | nil => simp [linCombVecQ, dotList]
    | cons p ps =>
      simp only [List.map_cons, linCombVecQ, dotList, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Int.cast_add, Int.cast_mul]
      rw [ih ps (fun q hq ↦ hdvd q (by simp [hq]))]
      conv_lhs => rw [← translateNum_div_eq hz (hdvd p (by simp))]
      ring

/-- If every vector in `cols` vanishes at coordinate `j`, then so does `linCombVecQ`. -/
private theorem linCombVecQ_apply_eq_zero {d : ℕ} (j : Fin d) (cs : List ℤ)
    (cols : List ((Fin d → ℤ) × (Fin d → ℚ))) (hzero : ∀ p ∈ cols, p.2 j = 0) :
    linCombVecQ cs (cols.map Prod.snd) j = 0 := by
  induction cs generalizing cols with
  | nil => simp [linCombVecQ]
  | cons c cs ih =>
    cases cols with
    | nil => simp [linCombVecQ]
    | cons p ps =>
      simp only [List.map_cons, linCombVecQ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hzero p (by simp), ih ps (fun q hq ↦ hzero q (by simp [hq]))]
      ring

/-- `linCombVec cs (cols.map Prod.fst)` lies in the subgroup generated by `cols`. -/
private theorem linCombVec_mem_closure {d : ℕ} (cs : List ℤ) (vs : List (Fin d → ℤ)) :
    linCombVec cs vs ∈ AddSubgroup.closure {v | v ∈ vs} := by
  induction cs generalizing vs with
  | nil => exact AddSubgroup.zero_mem _
  | cons c cs ih =>
    cases vs with
    | nil => exact AddSubgroup.zero_mem _
    | cons v vs =>
      simp only [linCombVec]
      refine AddSubgroup.add_mem _ ?_ ?_
      · exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) c
      · refine AddSubgroup.closure_mono (fun w hw ↦ ?_) (ih vs)
        exact List.mem_cons_of_mem v hw

private theorem foldl_argmax_mem {α : Type*} (score : α → ℕ) (S : Finset α)
    (init : α) (L : List α) (hinit : init ∈ S) (hL : ∀ x ∈ L, x ∈ S) :
    L.foldl (fun best x ↦ if score best < score x then x else best) init ∈ S := by
  induction L generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
    refine ih _ ?_ (fun y hy ↦ hL y (List.mem_cons_of_mem x hy))
    dsimp only
    split_ifs
    · exact hL x List.mem_cons_self
    · exact hinit

private theorem foldl_argmax_ge_init {α : Type*} (score : α → ℕ) (init : α) (L : List α) :
    score init ≤ score (L.foldl (fun best x ↦ if score best < score x then x else best) init) := by
  induction L generalizing init with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    split_ifs with hlt
    · exact hlt.le.trans (ih x)
    · exact ih init

private theorem foldl_argmax_ge_mem {α : Type*} (score : α → ℕ) (init : α) (L : List α)
    {y : α} (hy : y ∈ L) :
    score y ≤ score (L.foldl (fun best x ↦ if score best < score x then x else best) init) := by
  induction L generalizing init with
  | nil => cases hy
  | cons x xs ih =>
    simp only [List.mem_cons] at hy
    simp only [List.foldl_cons]
    rcases hy with rfl | hys
    · split_ifs with hlt
      · exact foldl_argmax_ge_init score y xs
      · exact (Nat.le_of_not_lt hlt).trans (foldl_argmax_ge_init score init xs)
    · exact ih _ hys

/-- Choose an active row in `remaining` maximizing `rowDenLcmList r cols` (Algorithm 1, line 5),
computed deterministically by scanning `List.finRange d`. -/
@[expose] def pickMaxLcmRow {d : ℕ} (remaining : Finset (Fin d))
    (hrem : remaining.Nonempty) (cols : List ((Fin d → ℤ) × (Fin d → ℚ))) : Fin d :=
  match hl : (List.finRange d).filter (fun i ↦ decide (i ∈ remaining)) with
  | [] =>
    absurd (by
      obtain ⟨r, hr⟩ := hrem
      have hmem : r ∈ (List.finRange d).filter (fun i ↦ decide (i ∈ remaining)) :=
        List.mem_filter.mpr ⟨List.mem_finRange r, decide_eq_true hr⟩
      rw [hl] at hmem
      exact List.not_mem_nil hmem) False.elim
  | r₀ :: rs =>
    rs.foldl (fun best r ↦
      if rowDenLcmList best cols < rowDenLcmList r cols then r else best) r₀

/-- The chosen row belongs to `remaining`. -/
theorem pickMaxLcmRow_mem {d : ℕ} (remaining : Finset (Fin d))
    (hrem : remaining.Nonempty) (cols : List ((Fin d → ℤ) × (Fin d → ℚ))) :
    pickMaxLcmRow remaining hrem cols ∈ remaining := by
  unfold pickMaxLcmRow
  split
  · rename_i hbot; exfalso
    obtain ⟨r, hr⟩ := hrem
    have hmem : r ∈ (List.finRange d).filter (fun i ↦ decide (i ∈ remaining)) :=
      List.mem_filter.mpr ⟨List.mem_finRange r, decide_eq_true hr⟩
    rw [hbot] at hmem
    exact List.not_mem_nil hmem
  · rename_i r₀ rs hl
    have hmem_all : ∀ x ∈ r₀ :: rs, x ∈ remaining := fun x hx ↦ by
      rw [← hl] at hx
      exact of_decide_eq_true (List.mem_filter.mp hx).2
    exact foldl_argmax_mem (fun r ↦ rowDenLcmList r cols) remaining r₀ rs
      (hmem_all r₀ List.mem_cons_self) (fun x hx ↦ hmem_all x (List.mem_cons_of_mem r₀ hx))

/-- The chosen row achieves the maximum denominator lcm among all remaining rows. -/
theorem pickMaxLcmRow_max {d : ℕ} (remaining : Finset (Fin d))
    (hrem : remaining.Nonempty) (cols : List ((Fin d → ℤ) × (Fin d → ℚ)))
    {r : Fin d} (hr : r ∈ remaining) :
    rowDenLcmList r cols ≤ rowDenLcmList (pickMaxLcmRow remaining hrem cols) cols := by
  unfold pickMaxLcmRow
  split
  · rename_i hbot; exfalso
    have hmem : r ∈ (List.finRange d).filter (fun i ↦ decide (i ∈ remaining)) :=
      List.mem_filter.mpr ⟨List.mem_finRange r, decide_eq_true hr⟩
    rw [hbot] at hmem
    exact List.not_mem_nil hmem
  · rename_i r₀ rs hl
    have hmem : r ∈ r₀ :: rs := by
      rw [← hl]
      exact List.mem_filter.mpr ⟨List.mem_finRange r, decide_eq_true hr⟩
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hrs
    · exact foldl_argmax_ge_init (fun r ↦ rowDenLcmList r cols) r rs
    · exact foldl_argmax_ge_mem (fun r ↦ rowDenLcmList r cols) r₀ rs hrs

/-- Reduce a vector `(v, x)` modulo `{B.col j | j ∈ S}` so that every coordinate `j ∈ S` lies
in `[0, 1)` (maintaining `‖X‖_∞ ≤ 1`, `main.tex:340`). -/
@[expose] def reduceModBasis {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) (S : Finset (Fin d))
    (p : (Fin d → ℤ) × (Fin d → ℚ)) : (Fin d → ℤ) × (Fin d → ℚ) :=
  (p.1 - ∑ j ∈ S, Int.floor (p.2 j) • B.col j,
   p.2 - ∑ j ∈ S, ((Int.floor (p.2 j) : ℤ) : ℚ) • (Pi.single j (1 : ℚ) : Fin d → ℚ))

/-- `reduceModBasis` preserves the coordinate identity `B x = v`. -/
private theorem reduceModBasis_mulVec {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) (S : Finset (Fin d))
    (p : (Fin d → ℤ) × (Fin d → ℚ))
    (hp : (B.map (Int.cast : ℤ → ℚ)) *ᵥ p.2 = fun i ↦ (p.1 i : ℚ)) :
    (B.map (Int.cast : ℤ → ℚ)) *ᵥ (reduceModBasis B S p).2 =
      fun i ↦ ((reduceModBasis B S p).1 i : ℚ) := by
  ext i
  simp only [reduceModBasis, Matrix.mulVec_sub, Pi.sub_apply, Finset.sum_apply, zsmul_eq_mul,
    Int.cast_sub, Int.cast_sum]
  rw [congrFun hp i]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.map_apply]
  have hsingle : ∀ j : Fin d,
      (∑ k : Fin d, (B i k : ℚ) *
          (((Int.floor (p.2 j) : ℤ) : ℚ) * (Pi.single j (1 : ℚ) : Fin d → ℚ) k)) =
        ((Int.floor (p.2 j) : ℤ) : ℚ) * (B i j : ℚ) := fun j ↦ by
    rw [Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  calc ∑ k : Fin d, (B i k : ℚ) *
          ∑ j ∈ S, ((Int.floor (p.2 j) : ℤ) : ℚ) * (Pi.single j (1 : ℚ) : Fin d → ℚ) k
      = ∑ k : Fin d, ∑ j ∈ S, (B i k : ℚ) *
          (((Int.floor (p.2 j) : ℤ) : ℚ) * (Pi.single j (1 : ℚ) : Fin d → ℚ) k) := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
    _ = ∑ j ∈ S, ∑ k : Fin d, (B i k : ℚ) *
          (((Int.floor (p.2 j) : ℤ) : ℚ) * (Pi.single j (1 : ℚ) : Fin d → ℚ) k) :=
        Finset.sum_comm
    _ = ∑ j ∈ S, ((Int.floor (p.2 j) : ℤ) : ℚ) * (B i j : ℚ) :=
        Finset.sum_congr rfl fun j _ ↦ hsingle j
    _ = ∑ j ∈ S, (((Int.floor (p.2 j) : ℤ) * B.col j i : ℤ) : ℚ) := by
        refine Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.col_apply]

/-- `reduceModBasis` leaves coordinates outside `S` unchanged. -/
private theorem reduceModBasis_snd_of_not_mem {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ)
    (S : Finset (Fin d)) (p : (Fin d → ℤ) × (Fin d → ℚ)) {j : Fin d} (hj : j ∉ S) :
    (reduceModBasis B S p).2 j = p.2 j := by
  simp only [reduceModBasis, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h0 : ∑ k ∈ S, ((Int.floor (p.2 k) : ℤ) : ℚ) * (Pi.single k (1 : ℚ) : Fin d → ℚ) j = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkj : j ≠ k := fun h ↦ hj (h ▸ hk)
    simp [Pi.single_eq_of_ne hkj]
  rw [h0, sub_zero]

/-- `reduceModBasis` puts every coordinate `j ∈ S` in `[0, 1)`. -/
private theorem reduceModBasis_snd_mem_Ico {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ)
    (S : Finset (Fin d)) (p : (Fin d → ℤ) × (Fin d → ℚ)) {j : Fin d} (hj : j ∈ S) :
    0 ≤ (reduceModBasis B S p).2 j ∧ (reduceModBasis B S p).2 j < 1 := by
  simp only [reduceModBasis, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ k ∈ S, ((Int.floor (p.2 k) : ℤ) : ℚ) * (Pi.single k (1 : ℚ) : Fin d → ℚ) j =
      ((Int.floor (p.2 j) : ℤ) : ℚ) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Pi.single_eq_of_ne (Ne.symm hkj)]
    · intro hnot; exact absurd hj hnot
  rw [hsum]
  exact ⟨sub_nonneg.mpr (Int.floor_le (p.2 j)), by linarith [Int.lt_floor_add_one (p.2 j)]⟩

/-- Subgroup spanned by `{B.col j | j ∈ S}` together with the integer vectors in `cols`. -/
@[expose] def stateSpan {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) (S : Finset (Fin d))
    (cols : List ((Fin d → ℤ) × (Fin d → ℚ))) : AddSubgroup (Fin d → ℤ) :=
  AddSubgroup.closure ((fun j ↦ B.col j) '' (S : Set (Fin d))) ⊔
    AddSubgroup.closure {v | v ∈ cols.map Prod.fst}

/-- Mutable state of Algorithm 1 (`alg:fasteuclidean`). -/
@[ext] structure GEAState (d : ℕ) where
  /-- Unprocessed column indices of `B`. -/
  remaining : Finset (Fin d)
  /-- Current projected vectors paired with their rational `B`-coordinates. -/
  cols : List ((Fin d → ℤ) × (Fin d → ℚ))
  /-- Current intermediate matrix `B^{(i)}`. -/
  curMat : Matrix (Fin d) (Fin d) ℤ
  /-- Denominator `z_i` recorded at each processed column index. -/
  denoms : Fin d → ℕ
  /-- Columns already computed into `S` (indices `∉ remaining`). -/
  processed : Finset (Fin d)

/-- One iteration of Algorithm 1 (`alg:fasteuclidean`, lines 5–10) processing pivot row
`r ∈ st.remaining`. -/
@[expose] def generalizedEuclidStep {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ)
    (st : GEAState d) (hrem : st.remaining.Nonempty) : GEAState d :=
  let r := pickMaxLcmRow st.remaining hrem st.cols
  let z := rowDenLcmList r st.cols
  let ys := st.cols.map fun p ↦ translateNum z (p.2 r)
  let coeffs := bezoutList ((z : ℤ) :: ys)
  let α0 := coeffs.headD 0
  let αs := coeffs.tail
  let sRaw : Fin d → ℤ := α0 • B.col r + linCombVec αs (st.cols.map Prod.fst)
  let xRaw : Fin d → ℚ := (α0 : ℚ) • Pi.single r 1 + linCombVecQ αs (st.cols.map Prod.snd)
  let rem' := st.remaining.erase r
  let sPair := reduceModBasis B rem' (sRaw, xRaw)
  let s := sPair.1
  let xS := sPair.2
  let bProj := reduceModBasis B rem' (B.col r - (z : ℤ) • s, Pi.single r 1 - (z : ℚ) • xS)
  let colsProj := st.cols.map fun p ↦
    let y := translateNum z (p.2 r)
    reduceModBasis B rem' (p.1 - y • s, p.2 - (y : ℚ) • xS)
  { remaining := rem'
    cols := bProj :: colsProj
    curMat := st.curMat.updateCol r s
    denoms := Function.update st.denoms r z
    processed := insert r st.processed }

/-- Loop invariant for Algorithm 1 (`alg:fasteuclidean`). -/
structure GEAInv {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) (initLattice : AddSubgroup (Fin d → ℤ))
    (st : GEAState d) : Prop where
  /-- `remaining` and `processed` partition `Fin d`. -/
  disjoint : Disjoint st.remaining st.processed
  /-- `remaining ∪ processed = univ`. -/
  union_eq : st.remaining ∪ st.processed = Finset.univ
  /-- Unprocessed columns of `curMat` still equal the corresponding columns of `B`. -/
  curMat_rem : ∀ j ∈ st.remaining, st.curMat.col j = B.col j
  /-- Every vector in `cols` satisfies `B x = v`. -/
  cols_mulVec : ∀ p ∈ st.cols, (B.map (Int.cast : ℤ → ℚ)) *ᵥ p.2 = fun i ↦ (p.1 i : ℚ)
  /-- Every vector in `cols` lies in `span {B.col j | j ∈ remaining}` (zero on `processed`). -/
  cols_zero : ∀ p ∈ st.cols, ∀ j ∈ st.processed, p.2 j = 0
  /-- Denominators are strictly positive everywhere, and equal `1` on unprocessed columns. -/
  denoms_pos : ∀ j : Fin d, 0 < st.denoms j
  /-- Unprocessed denominators are `1`. -/
  denoms_rem : ∀ j ∈ st.remaining, st.denoms j = 1
  /-- Running determinant invariant: `det B = det curMat · ∏_{j ∈ processed} z_j`. -/
  det_eq : B.det = st.curMat.det * ∏ j ∈ st.processed, (st.denoms j : ℤ)
  /-- Running lattice invariant: `initLattice = span(processed cols of curMat) ⊔ stateSpan`. -/
  lattice_eq : initLattice =
    AddSubgroup.closure ((fun j ↦ st.curMat.col j) '' (st.processed : Set (Fin d))) ⊔
      stateSpan B st.remaining st.cols
  /-- Processed columns satisfy the modulo-1 norm bound `|S_{ij}| ≤ d · ‖B‖_∞`. -/
  processed_bound : ∀ j ∈ st.processed, ∀ i : Fin d, (st.curMat i j).natAbs ≤ d * matInfNorm B

/-- Helper: `∑ j ∈ S, q_j • B.col j` lies in the subgroup spanned by `{B.col j | j ∈ S}`. -/
private theorem sum_smul_col_mem {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) (S : Finset (Fin d))
    (q : Fin d → ℤ) :
    (∑ j ∈ S, q j • B.col j) ∈ AddSubgroup.closure ((fun j ↦ B.col j) '' (S : Set (Fin d))) := by
  refine AddSubgroup.sum_mem _ fun j hj ↦ ?_
  have hmem : B.col j ∈ (fun j ↦ B.col j) '' (S : Set (Fin d)) := ⟨j, hj, rfl⟩
  exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure hmem) (q j)

/-- Helper: `(reduceModBasis B S p).1` and `p.1` differ by an element of
`span {B.col j | j ∈ S}`. -/
private theorem reduceModBasis_sub_mem {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) (S : Finset (Fin d))
    (p : (Fin d → ℤ) × (Fin d → ℚ)) :
    p.1 - (reduceModBasis B S p).1 ∈
      AddSubgroup.closure ((fun j ↦ B.col j) '' (S : Set (Fin d))) := by
  have heq : p.1 - (reduceModBasis B S p).1 = ∑ j ∈ S, Int.floor (p.2 j) • B.col j := by
    simp [reduceModBasis]
  rw [heq]
  exact sum_smul_col_mem B S (fun j ↦ Int.floor (p.2 j))

/-- Preservation of `GEAInv` across one iteration of Algorithm 1 (`generalizedEuclidStep`),
including the exact one-step determinant identity `det curMat = z · det curMat'` (Lemma 4). -/
theorem generalizedEuclidStep_inv {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ)
    (initLattice : AddSubgroup (Fin d → ℤ)) (st : GEAState d)
    (hinv : GEAInv B initLattice st) (hrem : st.remaining.Nonempty) :
    GEAInv B initLattice (generalizedEuclidStep B st hrem) ∧
      st.curMat.det =
        (rowDenLcmList (pickMaxLcmRow st.remaining hrem st.cols) st.cols : ℤ) *
          (generalizedEuclidStep B st hrem).curMat.det := by
  set r := pickMaxLcmRow st.remaining hrem st.cols
  have hr_mem : r ∈ st.remaining := pickMaxLcmRow_mem st.remaining hrem st.cols
  have hr_not_proc : r ∉ st.processed := Finset.disjoint_left.mp hinv.disjoint hr_mem
  set z := rowDenLcmList r st.cols
  have hzpos : 0 < z := rowDenLcmList_pos r st.cols
  set ys := st.cols.map fun p ↦ translateNum z (p.2 r)
  set coeffs := bezoutList ((z : ℤ) :: ys)
  set α0 := coeffs.headD 0
  set αs := coeffs.tail
  set sRaw : Fin d → ℤ := α0 • B.col r + linCombVec αs (st.cols.map Prod.fst)
  set xRaw : Fin d → ℚ := (α0 : ℚ) • Pi.single r 1 + linCombVecQ αs (st.cols.map Prod.snd)
  set rem' := st.remaining.erase r
  set sPair := reduceModBasis B rem' (sRaw, xRaw)
  set s := sPair.1
  set xS := sPair.2
  have hcoeffs_cons : coeffs = α0 :: αs := by
    have hlen : coeffs.length = ((z : ℤ) :: ys).length := bezoutList_length _
    cases h : coeffs with
    | nil => simp [h] at hlen
    | cons a as => simp [α0, αs, h]
  have hbezout : α0 * (z : ℤ) + dotList αs ys = 1 := by
    have h1 := dotList_bezoutList ((z : ℤ) :: ys)
    have h2 := listGcd_rowDenLcmList_eq_one r st.cols
    change dotList coeffs ((z : ℤ) :: ys) = (listGcd ((z : ℤ) :: ys) : ℤ) at h1
    rw [hcoeffs_cons, dotList, h2] at h1
    simpa using h1
  have hsRaw_mulVec : (B.map (Int.cast : ℤ → ℚ)) *ᵥ xRaw = fun i ↦ (sRaw i : ℚ) := by
    simp only [xRaw, sRaw, Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [mulVec_linCombVecQ B αs st.cols hinv.cols_mulVec]
    ext i
    simp [Matrix.mulVec_single]
  have hs_mulVec : (B.map (Int.cast : ℤ → ℚ)) *ᵥ xS = fun i ↦ (s i : ℚ) :=
    reduceModBasis_mulVec B rem' (sRaw, xRaw) hsRaw_mulVec
  have hxRaw_r : xRaw r = (z : ℚ)⁻¹ := by
    simp only [xRaw, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
    rw [linCombVecQ_apply_eq_div r z hzpos αs st.cols (fun p hp ↦ den_dvd_rowDenLcmList r hp)]
    have hz0 : (z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hzpos.ne'
    have hbezQ : (α0 : ℚ) * (z : ℚ) + (dotList αs ys : ℚ) = 1 := by exact_mod_cast hbezout
    field_simp [hz0]
    linarith
  have hxS_r : xS r = (z : ℚ)⁻¹ := by
    have hr_not_rem' : r ∉ rem' := Finset.notMem_erase r st.remaining
    rw [show xS r = (reduceModBasis B rem' (sRaw, xRaw)).2 r from rfl,
      reduceModBasis_snd_of_not_mem B rem' (sRaw, xRaw) hr_not_rem']
    exact hxRaw_r
  have hxS_proc : ∀ j ∈ st.processed, xS j = 0 := by
    intro j hj
    have hj_not_rem : j ∉ st.remaining := Finset.disjoint_right.mp hinv.disjoint hj
    have hj_not_rem' : j ∉ rem' := fun h ↦ hj_not_rem (Finset.mem_of_mem_erase h)
    have hjr : j ≠ r := fun h ↦ hr_not_proc (h ▸ hj)
    rw [show xS j = (reduceModBasis B rem' (sRaw, xRaw)).2 j from rfl,
      reduceModBasis_snd_of_not_mem B rem' (sRaw, xRaw) hj_not_rem']
    simp only [xRaw, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hjr, mul_zero,
      zero_add]
    exact linCombVecQ_apply_eq_zero j αs st.cols (fun p hp ↦ hinv.cols_zero p hp j hj)
  have hcurMat_xS : (st.curMat.map (Int.cast : ℤ → ℚ)) *ᵥ xS = fun i ↦ (s i : ℚ) := by
    rw [← hs_mulVec]
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ st.remaining
    · have hcol := congrFun (hinv.curMat_rem j hj) i
      simp only [Matrix.col_apply] at hcol
      rw [hcol]
    · have hj_proc : j ∈ st.processed := by
        have hun := Finset.mem_union.mp (hinv.union_eq ▸ Finset.mem_univ j)
        exact hun.resolve_left hj
      rw [hxS_proc j hj_proc, mul_zero, mul_zero]
  have hstepDet : st.curMat.det = (z : ℤ) * (st.curMat.updateCol r s).det :=
    det_eq_mul_det_updateCol_of_mulVec_coord st.curMat r s xS z hzpos hcurMat_xS hxS_r
  have hs_bound : ∀ i : Fin d, (s i).natAbs ≤ d * matInfNorm B := by
    intro i
    have hxS_01 : ∀ j : Fin d, |xS j| ≤ 1 := fun j ↦ by
      by_cases hjp : j ∈ st.processed
      · rw [hxS_proc j hjp]; norm_num
      · by_cases hjr : j = r
        · subst hjr
          rw [hxS_r, abs_of_nonneg (by positivity)]
          have hz1 : (1 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hzpos
          exact inv_le_one_of_one_le₀ hz1
        · have hj_rem : j ∈ st.remaining := by
            have hun := Finset.mem_union.mp (hinv.union_eq ▸ Finset.mem_univ j)
            exact hun.resolve_right hjp
          have hj_rem' : j ∈ rem' := Finset.mem_erase.mpr ⟨hjr, hj_rem⟩
          have hIco := reduceModBasis_snd_mem_Ico B rem' (sRaw, xRaw) hj_rem'
          rw [abs_of_nonneg hIco.1]
          exact hIco.2.le
    have hq : |(s i : ℚ)| ≤ ((d * matInfNorm B : ℕ) : ℚ) := by
      have hi := congrFun hs_mulVec i
      rw [← hi]
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      calc |∑ j : Fin d, (B i j : ℚ) * xS j|
          ≤ ∑ j : Fin d, |(B i j : ℚ) * xS j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin d, |(B i j : ℚ)| * |xS j| := by
            refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
        _ ≤ ∑ _j : Fin d, (matInfNorm B : ℚ) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have habsB : |(B i j : ℚ)| ≤ (matInfNorm B : ℚ) := by
              have h := abs_entry_le_matInfNorm B i j
              exact_mod_cast h
            calc |(B i j : ℚ)| * |xS j| ≤ (matInfNorm B : ℚ) * 1 :=
                  mul_le_mul habsB (hxS_01 j) (abs_nonneg _) (by positivity)
              _ = (matInfNorm B : ℚ) := mul_one _
        _ = ((d * matInfNorm B : ℕ) : ℚ) := by
            simp [Finset.sum_const, Finset.card_univ]
    have hnat : ((s i).natAbs : ℚ) ≤ ((d * matInfNorm B : ℕ) : ℚ) := by
      have habs : |(s i : ℚ)| = ((s i).natAbs : ℚ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rwa [← habs]
    exact_mod_cast hnat
  -- Check the full GEAInv for the updated state
  set st' := generalizedEuclidStep B st hrem
  have hst_rem : st'.remaining = rem' := rfl
  have hst_proc : st'.processed = insert r st.processed := rfl
  have hst_cur : st'.curMat = st.curMat.updateCol r s := rfl
  have hst_den : st'.denoms = Function.update st.denoms r z := rfl
  have hst_cols : st'.cols =
      reduceModBasis B rem' (B.col r - (z : ℤ) • s, Pi.single r 1 - (z : ℚ) • xS) ::
      st.cols.map (fun p ↦
        reduceModBasis B rem'
          (p.1 - translateNum z (p.2 r) • s, p.2 - (translateNum z (p.2 r) : ℚ) • xS)) := rfl
  refine ⟨{
    disjoint := by
      rw [hst_rem, hst_proc]
      refine Finset.disjoint_left.mpr fun j hj hj' ↦ ?_
      simp only [rem', Finset.mem_erase, Finset.mem_insert] at hj hj'
      rcases hj' with rfl | hjproc
      · exact hj.1 rfl
      · exact Finset.disjoint_left.mp hinv.disjoint hj.2 hjproc
    union_eq := by
      rw [hst_rem, hst_proc]
      ext j
      simp only [rem', Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_univ, iff_true]
      by_cases hjr : j = r
      · right; left; exact hjr
      · have hun := Finset.mem_union.mp (hinv.union_eq ▸ Finset.mem_univ j)
        rcases hun with h1 | h2
        · left; exact ⟨hjr, h1⟩
        · right; right; exact h2
    curMat_rem := by
      intro j hj
      rw [hst_rem] at hj
      rw [hst_cur]
      simp only [rem', Finset.mem_erase] at hj
      have hcol : (st.curMat.updateCol r s).col j = st.curMat.col j := by
        ext i; simp [Matrix.updateCol_ne hj.1]
      rw [hcol]
      exact hinv.curMat_rem j hj.2
    cols_mulVec := by
      intro p hp
      rw [hst_cols] at hp
      simp only [List.mem_cons, List.mem_map] at hp
      rcases hp with rfl | ⟨q, hq, rfl⟩
      · refine reduceModBasis_mulVec B rem' _ ?_
        dsimp only
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hs_mulVec]
        ext i; simp [Matrix.mulVec_single]
      · refine reduceModBasis_mulVec B rem' _ ?_
        dsimp only
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hs_mulVec, hinv.cols_mulVec q hq]
        ext i; simp
    cols_zero := by
      intro p hp j hj
      rw [hst_cols] at hp
      rw [hst_proc] at hj
      simp only [List.mem_cons, List.mem_map, Finset.mem_insert] at hp hj
      have hj_not_rem' : j ∉ rem' := by
        rcases hj with rfl | hjproc
        · exact Finset.notMem_erase r st.remaining
        · intro h; exact Finset.disjoint_left.mp hinv.disjoint (Finset.mem_of_mem_erase h) hjproc
      rcases hp with rfl | ⟨q, hq, rfl⟩
      · rw [reduceModBasis_snd_of_not_mem B rem' _ hj_not_rem']
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rcases hj with rfl | hjproc
        · rw [Pi.single_eq_same, hxS_r]
          have hz0 : (z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hzpos.ne'
          field_simp [hz0]
          ring
        · have hjr : j ≠ r := fun h ↦ hr_not_proc (h ▸ hjproc)
          rw [Pi.single_eq_of_ne hjr, hxS_proc j hjproc]; ring
      · rw [reduceModBasis_snd_of_not_mem B rem' _ hj_not_rem']
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rcases hj with rfl | hjproc
        · rw [hxS_r]
          have htr := translateNum_div_eq hzpos (den_dvd_rowDenLcmList r hq)
          rw [← div_eq_mul_inv, htr, sub_self]
        · rw [hinv.cols_zero q hq j hjproc, hxS_proc j hjproc]; ring
    denoms_pos := by
      intro j
      rw [hst_den]
      by_cases hjr : j = r
      · subst hjr; rw [Function.update_self]; exact hzpos
      · rw [Function.update_of_ne hjr]; exact hinv.denoms_pos j
    denoms_rem := by
      intro j hj
      rw [hst_rem] at hj
      rw [hst_den]
      simp only [rem', Finset.mem_erase] at hj
      rw [Function.update_of_ne hj.1]
      exact hinv.denoms_rem j hj.2
    det_eq := by
      rw [hst_cur, hst_proc, hst_den]
      rw [Finset.prod_insert hr_not_proc, Function.update_self]
      have hprod : ∏ j ∈ st.processed, (Function.update st.denoms r z j : ℤ) =
          ∏ j ∈ st.processed, (st.denoms j : ℤ) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hjr : j ≠ r := fun h ↦ hr_not_proc (h ▸ hj)
        rw [Function.update_of_ne hjr]
      rw [hprod, hinv.det_eq, hstepDet]
      ring
    lattice_eq := by
      -- Show that replacing `B.col r` and `st.cols` by `s` and projected `cols'` preserves the
      -- span.
      rw [hinv.lattice_eq]
      let P := AddSubgroup.closure ((fun j ↦ st.curMat.col j) '' (st.processed : Set (Fin d)))
      let P' := AddSubgroup.closure
        ((fun j ↦ st'.curMat.col j) '' (st'.processed : Set (Fin d)))
      have hP' : P' = P ⊔ AddSubgroup.closure {s} := by
        have himg : (fun j ↦ st'.curMat.col j) '' (st'.processed : Set (Fin d)) =
            insert s ((fun j ↦ st.curMat.col j) '' (st.processed : Set (Fin d))) := by
          rw [hst_cur, hst_proc]
          ext v
          simp only [Finset.coe_insert, Set.mem_image, Set.mem_insert_iff]
          constructor
          · rintro ⟨j, rfl | hj, rfl⟩
            · left; ext i; simp [Matrix.updateCol_self]
            · right
              have hjr : j ≠ r := fun h ↦ hr_not_proc (h ▸ hj)
              exact ⟨j, hj, by ext i; simp [Matrix.updateCol_ne hjr]⟩
          · rintro (rfl | ⟨j, hj, rfl⟩)
            · exact ⟨r, Or.inl rfl, by ext i; simp [Matrix.updateCol_self]⟩
            · have hjr : j ≠ r := fun h ↦ hr_not_proc (h ▸ hj)
              exact ⟨j, Or.inr hj, by ext i; simp [Matrix.updateCol_ne hjr]⟩
        simp only [P', P, himg, Set.insert_eq, AddSubgroup.closure_union, sup_comm]
      rw [show AddSubgroup.closure ((fun j ↦ st'.curMat.col j) '' (st'.processed : Set (Fin d))) =
          P' from rfl, hP', sup_assoc, hst_rem]
      congr 1
      -- Need: `stateSpan B st.remaining st.cols = closure {s} ⊔ stateSpan B rem' st'.cols`
      let L1 := stateSpan B st.remaining st.cols
      let L2 := AddSubgroup.closure {s} ⊔ stateSpan B rem' st'.cols
      have hBrem_le : AddSubgroup.closure ((fun j ↦ B.col j) '' (rem' : Set (Fin d))) ≤ L1 := by
        refine le_trans (AddSubgroup.closure_mono ?_) le_sup_left
        exact Set.image_mono (Finset.erase_subset r st.remaining)
      have hBrem_le2 : AddSubgroup.closure ((fun j ↦ B.col j) '' (rem' : Set (Fin d))) ≤ L2 :=
        le_trans le_sup_left le_sup_right
      have hs_mem_L1 : s ∈ L1 := by
        have hsRaw_mem : sRaw ∈ L1 := by
          refine AddSubgroup.add_mem _ ?_ ?_
          · have hrcol : B.col r ∈ AddSubgroup.closure
                ((fun j ↦ B.col j) '' (st.remaining : Set (Fin d))) :=
              AddSubgroup.subset_closure ⟨r, hr_mem, rfl⟩
            exact AddSubgroup.zsmul_mem _ ((le_sup_left : _ ≤ L1) hrcol) α0
          · exact (le_sup_right : _ ≤ L1) (linCombVec_mem_closure αs (st.cols.map Prod.fst))
        have hsub : sRaw - s ∈ L1 := hBrem_le (reduceModBasis_sub_mem B rem' (sRaw, xRaw))
        have heq : s = sRaw - (sRaw - s) := by abel
        rw [heq]
        exact AddSubgroup.sub_mem _ hsRaw_mem hsub
      apply le_antisymm
      · refine sup_le ?_ ?_
        · rw [AddSubgroup.closure_le]
          rintro v ⟨j, hj, rfl⟩
          by_cases hjr : j = r
          · subst hjr
            have hbProj_mem : (reduceModBasis B rem'
                (B.col r - (z : ℤ) • s, Pi.single r 1 - (z : ℚ) • xS)).1 ∈ L2 := by
              have hmem : (reduceModBasis B rem'
                  (B.col r - (z : ℤ) • s, Pi.single r 1 - (z : ℚ) • xS)).1 ∈
                  AddSubgroup.closure {v | v ∈ st'.cols.map Prod.fst} := by
                refine AddSubgroup.subset_closure ?_
                rw [hst_cols]; simp
              exact (le_sup_right : _ ≤ L2) ((le_sup_right : _ ≤ stateSpan B rem' st'.cols) hmem)
            have hdiff := hBrem_le2 (reduceModBasis_sub_mem B rem'
              (B.col r - (z : ℤ) • s, Pi.single r 1 - (z : ℚ) • xS))
            have hzs : (z : ℤ) • s ∈ L2 :=
              (le_sup_left : _ ≤ L2) (AddSubgroup.zsmul_mem _
                (AddSubgroup.subset_closure (Set.mem_singleton s)) (z : ℤ))
            have heq : B.col r = (z : ℤ) • s +
                ((B.col r - (z : ℤ) • s) - (reduceModBasis B rem'
                  (B.col r - (z : ℤ) • s, Pi.single r 1 - (z : ℚ) • xS)).1) +
                (reduceModBasis B rem'
                  (B.col r - (z : ℤ) • s, Pi.single r 1 - (z : ℚ) • xS)).1 := by abel
            dsimp only
            rw [heq]
            exact AddSubgroup.add_mem _ (AddSubgroup.add_mem _ hzs hdiff) hbProj_mem
          · have hjcol : B.col j ∈ AddSubgroup.closure
                ((fun j ↦ B.col j) '' (rem' : Set (Fin d))) :=
              AddSubgroup.subset_closure ⟨j, Finset.mem_erase.mpr ⟨hjr, hj⟩, rfl⟩
            exact hBrem_le2 hjcol
        · rw [AddSubgroup.closure_le]
          rintro v hv
          simp only [Set.mem_ofPred_eq, List.mem_map] at hv
          obtain ⟨q, hq, rfl⟩ := hv
          set y := translateNum z (q.2 r)
          have hqProj_mem : (reduceModBasis B rem' (q.1 - y • s, q.2 - (y : ℚ) • xS)).1 ∈ L2 := by
            have hmem : (reduceModBasis B rem' (q.1 - y • s, q.2 - (y : ℚ) • xS)).1 ∈
                AddSubgroup.closure {v | v ∈ st'.cols.map Prod.fst} := by
              refine AddSubgroup.subset_closure ?_
              rw [hst_cols]
              simp only [Set.mem_ofPred_eq, List.map_cons, List.mem_cons, List.mem_map]
              right
              exact ⟨_, ⟨q, hq, rfl⟩, rfl⟩
            exact (le_sup_right : _ ≤ L2) ((le_sup_right : _ ≤ stateSpan B rem' st'.cols) hmem)
          have hdiff := hBrem_le2 (reduceModBasis_sub_mem B rem' (q.1 - y • s, q.2 - (y : ℚ) • xS))
          have hys : y • s ∈ L2 :=
            (le_sup_left : _ ≤ L2) (AddSubgroup.zsmul_mem _
              (AddSubgroup.subset_closure (Set.mem_singleton s)) y)
          have heq : q.1 = y • s +
              ((q.1 - y • s) - (reduceModBasis B rem' (q.1 - y • s, q.2 - (y : ℚ) • xS)).1) +
              (reduceModBasis B rem' (q.1 - y • s, q.2 - (y : ℚ) • xS)).1 := by abel
          rw [heq]
          exact AddSubgroup.add_mem _ (AddSubgroup.add_mem _ hys hdiff) hqProj_mem
      · refine sup_le ?_ (sup_le hBrem_le ?_)
        · rw [AddSubgroup.closure_le]
          rintro v rfl
          exact hs_mem_L1
        · rw [AddSubgroup.closure_le]
          rintro v hv
          rw [hst_cols] at hv
          simp only [Set.mem_ofPred_eq, List.map_cons, List.mem_cons, List.mem_map] at hv
          rcases hv with rfl | ⟨_, ⟨q, hq, rfl⟩, rfl⟩
          · have hrcol : B.col r ∈ AddSubgroup.closure
                ((fun j ↦ B.col j) '' (st.remaining : Set (Fin d))) :=
              AddSubgroup.subset_closure ⟨r, hr_mem, rfl⟩
            have hraw : B.col r - (z : ℤ) • s ∈ L1 :=
              AddSubgroup.sub_mem _ ((le_sup_left : _ ≤ L1) hrcol)
                (AddSubgroup.zsmul_mem _ hs_mem_L1 (z : ℤ))
            have hdiff := hBrem_le (reduceModBasis_sub_mem B rem'
              (B.col r - (z : ℤ) • s, Pi.single r 1 - (z : ℚ) • xS))
            have heq : (reduceModBasis B rem'
                (B.col r - (z : ℤ) • s, Pi.single r 1 - (z : ℚ) • xS)).1 =
                (B.col r - (z : ℤ) • s) -
                ((B.col r - (z : ℤ) • s) - (reduceModBasis B rem'
                  (B.col r - (z : ℤ) • s, Pi.single r 1 - (z : ℚ) • xS)).1) := by abel
            rw [heq]
            exact AddSubgroup.sub_mem _ hraw hdiff
          · set y := translateNum z (q.2 r)
            have hqmem : q.1 ∈ AddSubgroup.closure {v | v ∈ st.cols.map Prod.fst} :=
              AddSubgroup.subset_closure (List.mem_map_of_mem hq)
            have hraw : q.1 - y • s ∈ L1 :=
              AddSubgroup.sub_mem _ ((le_sup_right : _ ≤ L1) hqmem)
                (AddSubgroup.zsmul_mem _ hs_mem_L1 y)
            have hdiff := hBrem_le (reduceModBasis_sub_mem B rem' (q.1 - y • s, q.2 - (y : ℚ) • xS))
            have heq : (reduceModBasis B rem' (q.1 - y • s, q.2 - (y : ℚ) • xS)).1 =
                (q.1 - y • s) -
                ((q.1 - y • s) - (reduceModBasis B rem' (q.1 - y • s, q.2 - (y : ℚ) • xS)).1) := by
              abel
            rw [heq]
            exact AddSubgroup.sub_mem _ hraw hdiff
    processed_bound := by
      intro j hj i
      rw [hst_proc] at hj
      rw [hst_cur]
      simp only [Finset.mem_insert] at hj
      rcases hj with rfl | hjproc
      · rw [Matrix.updateCol_self]; exact hs_bound i
      · have hjr : j ≠ r := fun h ↦ hr_not_proc (h ▸ hjproc)
        rw [Matrix.updateCol_ne hjr]; exact hinv.processed_bound j hjproc i
  }, hstepDet⟩

/-- Recursive driver running `k` steps of Algorithm 1 until `remaining` is empty. -/
@[expose] def generalizedEuclidLoop {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) :
    ℕ → GEAState d → GEAState d
  | 0, st => st
  | k + 1, st =>
    if hrem : st.remaining.Nonempty then
      generalizedEuclidLoop B k (generalizedEuclidStep B st hrem)
    else
      st

/-- Initial state for Algorithm 1 given starting basis `B`, additional columns `C`, and
rational coordinate matrix `X` solving `B X = C`. -/
@[expose] def initGEAState {d m : ℕ} (B : Matrix (Fin d) (Fin d) ℤ)
    (C : Matrix (Fin d) (Fin m) ℤ) (X : Matrix (Fin d) (Fin m) ℚ) : GEAState d :=
  { remaining := Finset.univ
    cols := List.ofFn fun k : Fin m ↦ (C.col k, X.col k)
    curMat := B
    denoms := fun _ ↦ 1
    processed := ∅ }

/-- Output of Algorithm 1 (`alg:fasteuclidean`): basis matrix `S` and denominators
`z_1, ..., z_d`. -/
@[ext] structure GEAOutput (d : ℕ) where
  /-- Returned basis matrix `S ∈ ℤ^{d × d}`. -/
  basis : Matrix (Fin d) (Fin d) ℤ
  /-- Denominators `z_i ≥ 1` computed in line 6 of Algorithm 1. -/
  denoms : Fin d → ℕ

/-- **Algorithm 1 (`alg:fasteuclidean`, §1.2 `main.tex:318-338`)**:
given nonsingular `B ∈ ℤ^{d × d}`, additional columns `C ∈ ℤ^{d × m}`, and `X ∈ ℚ^{d × m}` solving
`B X = C`, returns the lattice basis `S` and per-column denominators `z_i`. -/
@[expose] def generalizedEuclid {d m : ℕ} (B : Matrix (Fin d) (Fin d) ℤ)
    (C : Matrix (Fin d) (Fin m) ℤ) (X : Matrix (Fin d) (Fin m) ℚ) : GEAOutput d :=
  let final := generalizedEuclidLoop B d (initGEAState B C X)
  { basis := final.curMat, denoms := final.denoms }

/-- Initial state satisfies `GEAInv` whenever `B X = C`. -/
private theorem initGEAState_inv {d m : ℕ} (B : Matrix (Fin d) (Fin d) ℤ)
    (C : Matrix (Fin d) (Fin m) ℤ) (X : Matrix (Fin d) (Fin m) ℚ)
    (hBX : (B.map (Int.cast : ℤ → ℚ)) * X = C.map (Int.cast : ℤ → ℚ)) :
    GEAInv B (colLattice (colConcat B C)) (initGEAState B C X) where
  disjoint := Finset.disjoint_empty_right _
  union_eq := Finset.union_empty _
  curMat_rem _ _ := rfl
  cols_mulVec := by
    intro p hp
    simp only [initGEAState, List.mem_ofFn] at hp
    obtain ⟨k, rfl⟩ := hp
    ext i
    have hik := congrFun (congrFun hBX i) k
    simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, Matrix.col_apply] using hik
  cols_zero _ _ _ hj := (Finset.notMem_empty _ hj).elim
  denoms_pos _ := one_pos
  denoms_rem _ _ := rfl
  det_eq := by simp [initGEAState]
  lattice_eq := by
    simp only [initGEAState, Finset.coe_empty, Set.image_empty, AddSubgroup.closure_empty,
      bot_sup_eq, colLattice_colConcat, stateSpan]
    congr 1
    · rw [colLattice_eq_intLatticeSubgroup, Matrix.intLatticeSubgroup_eq_closure_cols]
      congr 1
      ext v; simp
    · have hC : colLattice C = AddSubgroup.closure (Set.range fun k : Fin m ↦ C.col k) := by
        apply le_antisymm
        · rintro v ⟨x, rfl⟩
          change C *ᵥ x ∈ _
          have hsum : C *ᵥ x = ∑ k : Fin m, x k • C.col k := by
            ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
          rw [hsum]
          exact AddSubgroup.sum_mem _ fun k _ ↦
            AddSubgroup.zsmul_mem _
              (AddSubgroup.subset_closure (⟨k, rfl⟩ : C.col k ∈ Set.range fun k : Fin m ↦ C.col k))
              (x k)
        · rw [AddSubgroup.closure_le]
          rintro v ⟨k, rfl⟩
          exact ⟨Pi.single k 1, by ext i; simp [Matrix.mulVec_single]⟩
      rw [hC]
      congr 1
      ext v
      simp [List.mem_ofFn]
  processed_bound _ hj := (Finset.notMem_empty _ hj).elim

/-- Running `generalizedEuclidLoop B k st` preserves `GEAInv` and clears `remaining` when
`st.remaining.card ≤ k`. -/
private theorem generalizedEuclidLoop_inv {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ)
    (initLattice : AddSubgroup (Fin d → ℤ)) :
    ∀ (k : ℕ) (st : GEAState d), GEAInv B initLattice st → st.remaining.card ≤ k →
      GEAInv B initLattice (generalizedEuclidLoop B k st) ∧
        (generalizedEuclidLoop B k st).remaining = ∅ := by
  intro k
  induction k with
  | zero =>
    intro st hinv hcard
    exact ⟨hinv, Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)⟩
  | succ k ih =>
    intro st hinv hcard
    simp only [generalizedEuclidLoop]
    split_ifs with hrem
    · have hstep := (generalizedEuclidStep_inv B initLattice st hinv hrem).1
      have hcard' : (generalizedEuclidStep B st hrem).remaining.card ≤ k := by
        simp only [generalizedEuclidStep]
        have hmem := pickMaxLcmRow_mem st.remaining hrem st.cols
        rw [Finset.card_erase_of_mem hmem]
        omega
      exact ih (generalizedEuclidStep B st hrem) hstep hcard'
    · exact ⟨hinv, Finset.not_nonempty_iff_eq_empty.mp hrem⟩

/-- Shared final-state invariant for `generalizedEuclidLoop B d (initGEAState B C X)`. -/
private theorem generalizedEuclidLoop_final_inv {d m : ℕ} (B : Matrix (Fin d) (Fin d) ℤ)
    (C : Matrix (Fin d) (Fin m) ℤ) (X : Matrix (Fin d) (Fin m) ℚ)
    (hBX : (B.map (Int.cast : ℤ → ℚ)) * X = C.map (Int.cast : ℤ → ℚ)) :
    let final := generalizedEuclidLoop B d (initGEAState B C X)
    GEAInv B (colLattice (colConcat B C)) final ∧
      final.remaining = ∅ ∧ final.processed = Finset.univ := by
  have hinit := initGEAState_inv B C X hBX
  have hcard : (initGEAState B C X).remaining.card ≤ d := by simp [initGEAState]
  obtain ⟨hfin, hempty⟩ := generalizedEuclidLoop_inv B (colLattice (colConcat B C)) d _ hinit hcard
  have hproc : (generalizedEuclidLoop B d (initGEAState B C X)).processed = Finset.univ := by
    have hu := hfin.union_eq
    rw [hempty, Finset.empty_union] at hu
    exact hu
  exact ⟨hfin, hempty, hproc⟩

/-- **Lemma 4 (`lem:absolute_value_of_det`, executable Algorithm 1, §2.2 `main.tex:443-449`)**:
for any `B ∈ ℤ^{d × d}`, `C ∈ ℤ^{d × m}`, and `X` solving `B X = C`, the output `(S, z)` of
Algorithm 1 satisfies `z_i ≥ 1` and `det(B) = det(S) · ∏_{i} z_i`. -/
theorem generalizedEuclid_det_eq_mul_prod {d m : ℕ} (B : Matrix (Fin d) (Fin d) ℤ)
    (C : Matrix (Fin d) (Fin m) ℤ) (X : Matrix (Fin d) (Fin m) ℚ)
    (hBX : (B.map (Int.cast : ℤ → ℚ)) * X = C.map (Int.cast : ℤ → ℚ)) :
    (∀ i : Fin d, 0 < (generalizedEuclid B C X).denoms i) ∧
    B.det = (generalizedEuclid B C X).basis.det *
      ∏ i : Fin d, ((generalizedEuclid B C X).denoms i : ℤ) := by
  obtain ⟨hfin, _, hproc⟩ := generalizedEuclidLoop_final_inv B C X hBX
  refine ⟨hfin.denoms_pos, ?_⟩
  have hd := hfin.det_eq
  rw [hproc] at hd
  exact hd

/-- **Theorem 1 (Correctness part, §1.2 `main.tex:342-345`)**: Algorithm 1 computes a basis `S` of
the lattice `ℒ(B ∪ C)` (i.e. `ℒ(S) = ℒ(B ∪ C)` and `det S ≠ 0` when `det B ≠ 0`). -/
theorem generalizedEuclid_colLattice_eq {d m : ℕ} (B : Matrix (Fin d) (Fin d) ℤ)
    (C : Matrix (Fin d) (Fin m) ℤ) (X : Matrix (Fin d) (Fin m) ℚ)
    (hBX : (B.map (Int.cast : ℤ → ℚ)) * X = C.map (Int.cast : ℤ → ℚ)) :
    colLattice (generalizedEuclid B C X).basis = colLattice (colConcat B C) := by
  obtain ⟨hfin, hempty, hproc⟩ := generalizedEuclidLoop_final_inv B C X hBX
  have hcols0 : ∀ p ∈ (generalizedEuclidLoop B d (initGEAState B C X)).cols, p.1 = 0 := by
    intro p hp
    have hx0 : p.2 = 0 := funext fun j ↦ hfin.cols_zero p hp j (hproc ▸ Finset.mem_univ j)
    have hmul := hfin.cols_mulVec p hp
    rw [hx0, Matrix.mulVec_zero] at hmul
    ext i
    have hi := congrFun hmul i
    simp only [Pi.zero_apply] at hi
    exact_mod_cast hi.symm
  have hspan_bot : stateSpan B (generalizedEuclidLoop B d (initGEAState B C X)).remaining
      (generalizedEuclidLoop B d (initGEAState B C X)).cols = ⊥ := by
    rw [stateSpan, hempty, Finset.coe_empty, Set.image_empty, AddSubgroup.closure_empty,
      bot_sup_eq, eq_bot_iff, AddSubgroup.closure_le]
    rintro v hv
    simp only [Set.mem_ofPred_eq, List.mem_map] at hv
    obtain ⟨p, hp, rfl⟩ := hv
    rw [hcols0 p hp]
    exact AddSubgroup.zero_mem _
  have hlat := hfin.lattice_eq
  rw [hspan_bot, sup_bot_eq, hproc] at hlat
  rw [hlat, colLattice_eq_intLatticeSubgroup, Matrix.intLatticeSubgroup_eq_closure_cols]
  congr 1
  ext v; simp [generalizedEuclid]

/-- If `B` is nonsingular (`B.det ≠ 0`), then the basis `S` returned by Algorithm 1 is also
nonsingular (`S.det ≠ 0`, so its columns are linearly independent). -/
theorem generalizedEuclid_det_ne_zero {d m : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) (hB : B.det ≠ 0)
    (C : Matrix (Fin d) (Fin m) ℤ) (X : Matrix (Fin d) (Fin m) ℚ)
    (hBX : (B.map (Int.cast : ℤ → ℚ)) * X = C.map (Int.cast : ℤ → ℚ)) :
    (generalizedEuclid B C X).basis.det ≠ 0 := by
  have ⟨_, hdet⟩ := generalizedEuclid_det_eq_mul_prod B C X hBX
  intro h0
  rw [h0, zero_mul] at hdet
  exact hB hdet

/-- Entry-size bound for the basis `S` returned by Algorithm 1 (`main.tex:340`):
`‖S‖_∞ ≤ d · ‖B‖_∞`. -/
theorem generalizedEuclid_infNorm_le {d m : ℕ} (B : Matrix (Fin d) (Fin d) ℤ)
    (C : Matrix (Fin d) (Fin m) ℤ) (X : Matrix (Fin d) (Fin m) ℚ)
    (hBX : (B.map (Int.cast : ℤ → ℚ)) * X = C.map (Int.cast : ℤ → ℚ)) :
    matInfNorm (generalizedEuclid B C X).basis ≤ d * matInfNorm B := by
  obtain ⟨hfin, _, hproc⟩ := generalizedEuclidLoop_final_inv B C X hBX
  refine matInfNorm_le_of_forall _ fun i j ↦ ?_
  exact hfin.processed_bound j (hproc ▸ Finset.mem_univ j) i

/-! ### Corollary 2 (`obs:abs_det`), Corollary 3 (`obs:same_sign_dets`),
  and Parallelepiped Volume -/

/-- **Corollary 2 (`obs:abs_det`, §2.2 `main.tex:453-458`)**:
if the generated lattice is `ℒ(B ∪ C) = ℤ^d`, then the returned basis `S` is unimodular and
`|det(B)| = ∏_{i=1}^d z_i`. -/
theorem generalizedEuclid_abs_det_eq_prod {d m : ℕ} (B : Matrix (Fin d) (Fin d) ℤ)
    (C : Matrix (Fin d) (Fin m) ℤ) (X : Matrix (Fin d) (Fin m) ℚ)
    (hBX : (B.map (Int.cast : ℤ → ℚ)) * X = C.map (Int.cast : ℤ → ℚ))
    (hlat : colLattice (colConcat B C) = ⊤) :
    IsUnimodular (generalizedEuclid B C X).basis ∧
      |B.det| = ∏ i : Fin d, ((generalizedEuclid B C X).denoms i : ℤ) := by
  have hSlat : colLattice (generalizedEuclid B C X).basis = ⊤ :=
    (generalizedEuclid_colLattice_eq B C X hBX).trans hlat
  have huni : IsUnimodular (generalizedEuclid B C X).basis :=
    isUnimodular_of_colLattice_eq_top hSlat
  obtain ⟨hpos, hdet⟩ := generalizedEuclid_det_eq_mul_prod B C X hBX
  refine ⟨huni, ?_⟩
  rw [hdet, abs_mul, huni, one_mul, abs_of_nonneg]
  exact Finset.prod_nonneg fun i _ ↦ Int.natCast_nonneg _

/-- **Corollary 3 (`obs:same_sign_dets`, §2.2 `main.tex:460-462`)**:
for every `B` and returned basis `S` of Algorithm 1, `sgn(det(B)) = sgn(det(S))`. -/
theorem generalizedEuclid_sign_det_eq {d m : ℕ} (B : Matrix (Fin d) (Fin d) ℤ)
    (C : Matrix (Fin d) (Fin m) ℤ) (X : Matrix (Fin d) (Fin m) ℚ)
    (hBX : (B.map (Int.cast : ℤ → ℚ)) * X = C.map (Int.cast : ℤ → ℚ)) :
    Int.sign B.det = Int.sign (generalizedEuclid B C X).basis.det := by
  obtain ⟨hpos, hdet⟩ := generalizedEuclid_det_eq_mul_prod B C X hBX
  have hprod_pos : (0 : ℤ) < ∏ i : Fin d, ((generalizedEuclid B C X).denoms i : ℤ) :=
    Finset.prod_pos fun i _ ↦ Int.natCast_pos.mpr (hpos i)
  rw [hdet, Int.sign_mul, Int.sign_eq_one_of_pos hprod_pos, mul_one]

/-- **Geometric parallelepiped volume tracking** (§1 `main.tex:228-237`, §2 `main.tex:366`):
along any Algorithm 1 trace, `vol(Π(B^{(k+1)})) · z_k = vol(Π(B^{(k)}))`. -/
theorem volume_parallelepiped_step {d : ℕ} (M M' : Matrix (Fin d) (Fin d) ℤ) (z : ℕ)
    (hdet : M.det = (z : ℤ) * M'.det) :
    MeasureTheory.volume (parallelepiped fun j : Fin d ↦ fun i : Fin d ↦ (M' i j : ℝ)) *
        (z : ENNReal) =
      MeasureTheory.volume (parallelepiped fun j : Fin d ↦ fun i : Fin d ↦ (M i j : ℝ)) := by
  rw [volume_parallelepiped_eq_abs_det, volume_parallelepiped_eq_abs_det, hdet]
  have hmul : |((z : ℤ) * M'.det : ℝ)| = |(M'.det : ℝ)| * (z : ℝ) := by
    rw [Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg z), mul_comm]
  rw [show (((z : ℤ) * M'.det : ℤ) : ℝ) = ((z : ℤ) * M'.det : ℝ) by push_cast; rfl, hmul,
    ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_natCast]

/-- Geometric volume product formula (§1 `main.tex:233-236`): when `ℒ(B ∪ C) = ℤ^d`,
`vol(Π(B)) = ∏_{i=1}^d z_i`. -/
theorem generalizedEuclid_volume_parallelepiped_eq_prod {d m : ℕ}
    (B : Matrix (Fin d) (Fin d) ℤ) (C : Matrix (Fin d) (Fin m) ℤ) (X : Matrix (Fin d) (Fin m) ℚ)
    (hBX : (B.map (Int.cast : ℤ → ℚ)) * X = C.map (Int.cast : ℤ → ℚ))
    (hlat : colLattice (colConcat B C) = ⊤) :
    MeasureTheory.volume (parallelepiped fun j : Fin d ↦ fun i : Fin d ↦ (B i j : ℝ)) =
      ∏ i : Fin d, ((generalizedEuclid B C X).denoms i : ENNReal) := by
  rw [volume_parallelepiped_eq_abs_det]
  have habs := (generalizedEuclid_abs_det_eq_prod B C X hBX hlat).2
  have hreal : |(B.det : ℝ)| = ((∏ i : Fin d, (generalizedEuclid B C X).denoms i : ℕ) : ℝ) := by
    rw [← Int.cast_abs, habs]
    push_cast
    rfl
  rw [hreal, ENNReal.ofReal_natCast, Nat.cast_prod]

end Papers.arxiv_2608_21932
