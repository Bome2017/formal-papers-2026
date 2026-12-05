module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Jolissaint, Kenichi Takemura, "A Mean
   Value Property in Powers of the Natural Square", arXiv:2609.05551 (v1),
   https://arxiv.org/abs/2609.05551v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2609_05551.HarmonicMatrix

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Disjoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Rotation Orbits and Mean-Value Properties of Harmonic Matrices

This module formalizes the quarter-turn clockwise grid rotation $\rho(i, j) = (j, n - 1 - i)$,
the four-term rotation-orbit sum identity for harmonic matrices, the concentric square ring
decomposition $C_k = C_{k,1} \sqcup C_{k,2} \sqcup C_{k,3} \sqcup C_{k,4}$ of cardinality $8k$,
the mean-value property over $C_k$, and the invariance of rotation-orbit sums across all
positive integer powers of harmonic matrices and of the natural square matrix $\mathbf{A}_n$.

## Main declarations

- `Papers.arxiv_2609_05551.rotCW`: quarter-turn clockwise rotation $(i, j) \mapsto (j, n - 1 - i)$
  on `Fin n × Fin n`.
- `Papers.arxiv_2609_05551.gridCenter`: the unique grid center $(m, m)$ with $m = (n - 1) / 2$
  for odd $n$.
- `Papers.arxiv_2609_05551.orbitSum`: sum of matrix entries along the four-step rotation orbit
  of $(i, j)$.
- `Papers.arxiv_2609_05551.IsHarmonic.orbitSum_eq`: orbit-sum identity
  $M_{i,j} + M_{j, n-1-i} + M_{n-1-i, n-1-j} + M_{n-1-j, i} = 4 M_{m,m}$ for odd $n$.
- `Papers.arxiv_2609_05551.IsHarmonic.pow_and_orbitSum`: for odd $n$ and $k \ge 1$, $M^k$ is
  harmonic and satisfies the rotation-orbit sum identity.
- `Papers.arxiv_2609_05551.naturalSquare_pow_orbitSum`: for odd $n$ and $\ell \ge 1$, every
  rotation-orbit sum of $\mathbf{A}_n^\ell$ equals $4 (\mathbf{A}_n^\ell)_{m,m}$.
- `Papers.arxiv_2609_05551.squareRing`: the concentric square ring $C_k$ at $\ell^\infty$-distance
  $k$ from $(m, m)$, with cardinality $8k$.
- `Papers.arxiv_2609_05551.IsHarmonic.sum_squareRing` and
  `Papers.arxiv_2609_05551.IsHarmonic.mean_squareRing`: sum and mean-value property of a
  harmonic matrix over $C_k$.

## Source correspondence

- `MeanPropertySquaresPJ_v3.tex` (`arXiv:2609.05551v1`), Section 2 ($\rho(i, j) = (j, n - 1 - i)$,
  orbit structure, and Theorem `\label{thm:main}`), Section 3 (sides $C_{k,1}, \dots, C_{k,4}$,
  $|C_k| = 8k$, and Theorem `\label{thm:mean}`), Section 4 (`\label{lem:orbit}` and Remark 8),
  and Section 5 (Proposition 9).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_05551

/-- Quarter-turn clockwise rotation $\rho(i, j) = (j, n - 1 - i)$ of the $n \times n$ index
grid `Fin n × Fin n`. -/
@[expose] def rotCW {n : ℕ} (p : Fin n × Fin n) : Fin n × Fin n :=
  (p.2, ⟨n - 1 - p.1.1, by omega⟩)

/-- Evaluation of `rotCW` on a pair `(i, j)`. -/
@[simp]
theorem rotCW_apply {n : ℕ} (i j : Fin n) :
    rotCW (i, j) = (j, ⟨n - 1 - i.1, by omega⟩) :=
  rfl

/-- Second iterate $\rho^2(i, j) = (n - 1 - i, n - 1 - j)$. -/
theorem rotCW_pow_two {n : ℕ} (p : Fin n × Fin n) :
    rotCW (rotCW p) = (⟨n - 1 - p.1.1, by omega⟩, ⟨n - 1 - p.2.1, by omega⟩) := by
  ext <;> simp [rotCW]

/-- Third iterate $\rho^3(i, j) = (n - 1 - j, i)$. -/
theorem rotCW_pow_three {n : ℕ} (p : Fin n × Fin n) :
    rotCW (rotCW (rotCW p)) = (⟨n - 1 - p.2.1, by omega⟩, p.1) := by
  ext
  · simp [rotCW]
  · simp only [rotCW]
    omega

/-- Fourth iterate $\rho^4 = \mathrm{id}$. -/
@[simp]
theorem rotCW_pow_four {n : ℕ} (p : Fin n × Fin n) :
    rotCW (rotCW (rotCW (rotCW p))) = p := by
  ext <;> simp [rotCW] <;> omega

/-- The quarter-turn clockwise rotation as an equivalence on `Fin n × Fin n`. -/
def rotCWEquiv (n : ℕ) : (Fin n × Fin n) ≃ (Fin n × Fin n) where
  toFun := rotCW
  invFun p := rotCW (rotCW (rotCW p))
  left_inv p := rotCW_pow_four p
  right_inv p := by
    dsimp only
    exact rotCW_pow_four p

/-- For odd $n$, the unique center index $m = (n - 1) / 2$ of `Fin n`. -/
@[expose] def gridCenter {n : ℕ} (hn : Odd n) : Fin n :=
  ⟨(n - 1) / 2, by
    rcases hn with ⟨t, rfl⟩
    omega⟩

/-- Twice the grid center index equals $n - 1$ when $n$ is odd. -/
theorem gridCenter_two_mul {n : ℕ} (hn : Odd n) :
    2 * (gridCenter hn : ℕ) = n - 1 := by
  rcases hn with ⟨k, rfl⟩
  simp [gridCenter]

/-- The center `(m, m)` is fixed by `rotCW`. -/
theorem rotCW_gridCenter {n : ℕ} (hn : Odd n) :
    rotCW (gridCenter hn, gridCenter hn) = (gridCenter hn, gridCenter hn) := by
  have hm := gridCenter_two_mul hn
  ext
  · simp [rotCW]
  · simp only [rotCW]
    omega

/-- For odd $n$, `(m, m)` is the unique fixed point of `rotCW`. -/
theorem rotCW_eq_self_iff {n : ℕ} (hn : Odd n) (p : Fin n × Fin n) :
    rotCW p = p ↔ p = (gridCenter hn, gridCenter hn) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, rotCW_gridCenter]⟩
  have hm := gridCenter_two_mul hn
  have h1 : p.2.1 = p.1.1 := congrArg (fun q ↦ q.1.1) h
  have h2 : n - 1 - p.1.1 = p.2.1 := congrArg (fun q ↦ q.2.1) h
  ext <;> simp [gridCenter] <;> omega

/-- For odd $n$, every off-center grid position $p \ne (m, m)$ has a four-element rotation orbit
consisting of pairwise distinct points $p, \rho(p), \rho^2(p), \rho^3(p)$. -/
theorem rotCW_orbit_pairwise_ne {n : ℕ} (hn : Odd n) {p : Fin n × Fin n}
    (hp : p ≠ (gridCenter hn, gridCenter hn)) :
    p ≠ rotCW p ∧
    p ≠ rotCW (rotCW p) ∧
    p ≠ rotCW (rotCW (rotCW p)) ∧
    rotCW p ≠ rotCW (rotCW p) ∧
    rotCW p ≠ rotCW (rotCW (rotCW p)) ∧
    rotCW (rotCW p) ≠ rotCW (rotCW (rotCW p)) := by
  have hfix : ∀ q : Fin n × Fin n, rotCW q = q → q = (gridCenter hn, gridCenter hn) :=
    fun q hq ↦ (rotCW_eq_self_iff hn q).mp hq
  have h01 : p ≠ rotCW p := fun h ↦ hp (hfix p h.symm)
  have h12 : rotCW p ≠ rotCW (rotCW p) := fun h ↦ h01 ((rotCWEquiv n).injective h)
  have h23 : rotCW (rotCW p) ≠ rotCW (rotCW (rotCW p)) :=
    fun h ↦ h12 ((rotCWEquiv n).injective h)
  have h02 : p ≠ rotCW (rotCW p) := by
    intro h
    have hm := gridCenter_two_mul hn
    have h1 : p.1.1 = n - 1 - p.1.1 := congrArg (fun q ↦ q.1.1) h
    have h2 : p.2.1 = n - 1 - p.2.1 := congrArg (fun q ↦ q.2.1) h
    apply hp
    ext <;> simp [gridCenter] <;> omega
  have h13 : rotCW p ≠ rotCW (rotCW (rotCW p)) := fun h ↦ h02 ((rotCWEquiv n).injective h)
  have h03 : p ≠ rotCW (rotCW (rotCW p)) := by
    intro h
    have h' : rotCW p = rotCW (rotCW (rotCW (rotCW p))) := congrArg rotCW h
    rw [rotCW_pow_four] at h'
    exact h01 h'.symm
  exact ⟨h01, h02, h03, h12, h13, h23⟩

/-- The four-term rotation-orbit sum
$M_{i,j} + M_{j, n-1-i} + M_{n-1-i, n-1-j} + M_{n-1-j, i}$. -/
@[expose] def orbitSum {n : ℕ} {R : Type*} [AddCommMonoid R] (M : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) : R :=
  M i j +
  M j ⟨n - 1 - i.1, by omega⟩ +
  M ⟨n - 1 - i.1, by omega⟩ ⟨n - 1 - j.1, by omega⟩ +
  M ⟨n - 1 - j.1, by omega⟩ i

/-- Unfolding definition of `orbitSum`. -/
theorem orbitSum_def {n : ℕ} {R : Type*} [AddCommMonoid R] (M : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) :
    orbitSum M i j =
      M i j +
      M j ⟨n - 1 - i.1, by omega⟩ +
      M ⟨n - 1 - i.1, by omega⟩ ⟨n - 1 - j.1, by omega⟩ +
      M ⟨n - 1 - j.1, by omega⟩ i :=
  rfl

/-- Evaluation of `orbitSum`. -/
@[simp]
theorem orbitSum_apply {n : ℕ} {R : Type*} [AddCommMonoid R] (M : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) :
    orbitSum M i j =
      M i j +
      M j ⟨n - 1 - i.1, by omega⟩ +
      M ⟨n - 1 - i.1, by omega⟩ ⟨n - 1 - j.1, by omega⟩ +
      M ⟨n - 1 - j.1, by omega⟩ i :=
  rfl

/-- `orbitSum M i j` equals the sum of entries of `M` at $p, \rho(p), \rho^2(p), \rho^3(p)$. -/
theorem orbitSum_eq_rotCW {n : ℕ} {R : Type*} [AddCommMonoid R] (M : Matrix (Fin n) (Fin n) R)
    (p : Fin n × Fin n) :
    orbitSum M p.1 p.2 =
      M p.1 p.2 +
      M (rotCW p).1 (rotCW p).2 +
      M (rotCW (rotCW p)).1 (rotCW (rotCW p)).2 +
      M (rotCW (rotCW (rotCW p))).1 (rotCW (rotCW (rotCW p))).2 := by
  rcases p with ⟨i, j⟩
  rw [rotCW_pow_three, rotCW_pow_two]
  simp only [orbitSum_apply, rotCW_apply]

/-- At the center `(m, m)` for odd $n$, `orbitSum M m m = 4 * M m m` for every matrix $M$. -/
theorem orbitSum_gridCenter {n : ℕ} {R : Type*} [CommSemiring R] (hn : Odd n)
    (M : Matrix (Fin n) (Fin n) R) :
    orbitSum M (gridCenter hn) (gridCenter hn) = 4 * M (gridCenter hn) (gridCenter hn) := by
  have hm := gridCenter_two_mul hn
  have hsub : (⟨n - 1 - (gridCenter hn).1, by omega⟩ : Fin n) = gridCenter hn := by
    ext
    simp only [gridCenter]
    omega
  simp only [orbitSum_apply, hsub]
  ring

/-- Orbit-sum identity: if $M$ is a harmonic $n \times n$ matrix with $n$ odd and
$m = (n - 1) / 2$, then for every index pair $(i, j)$,
$M_{i,j} + M_{j, n-1-i} + M_{n-1-i, n-1-j} + M_{n-1-j, i} = 4 M_{m,m}$. -/
theorem IsHarmonic.orbitSum_eq {n : ℕ} {R : Type*} [CommSemiring R] (hn : Odd n)
    {M : Matrix (Fin n) (Fin n) R} (hM : IsHarmonic M) (i j : Fin n) :
    orbitSum M i j = 4 * M (gridCenter hn) (gridCenter hn) := by
  rw [isHarmonic_iff] at hM
  rcases hM with ⟨α, β, γ, δ, hM⟩
  have hm2 : 2 * (gridCenter hn : ℕ) = n - 1 := gridCenter_two_mul hn
  have hi_nat : (n - 1 - i.1) + i.1 = 2 * (gridCenter hn : ℕ) := by omega
  have hj_nat : (n - 1 - j.1) + j.1 = 2 * (gridCenter hn : ℕ) := by omega
  let ir : R := (i.1 : R)
  let jr : R := (j.1 : R)
  let ir' : R := ((n - 1 - i.1 : ℕ) : R)
  let jr' : R := ((n - 1 - j.1 : ℕ) : R)
  let mr : R := ((gridCenter hn : ℕ) : R)
  have hi : ir' + ir = 2 * mr := by
    have hc : (((n - 1 - i.1) + i.1 : ℕ) : R) = ((2 * (gridCenter hn : ℕ) : ℕ) : R) :=
      congrArg Nat.cast hi_nat
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ir, ir', mr] using hc
  have hj : jr' + jr = 2 * mr := by
    have hc : (((n - 1 - j.1) + j.1 : ℕ) : R) = ((2 * (gridCenter hn : ℕ) : ℕ) : R) :=
      congrArg Nat.cast hj_nat
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, jr, jr', mr] using hc
  simp only [orbitSum_apply, hM, bilinPoly_apply]
  change
    (α * ir * jr + β * ir + γ * jr + δ) +
    (α * jr * ir' + β * jr + γ * ir' + δ) +
    (α * ir' * jr' + β * ir' + γ * jr' + δ) +
    (α * jr' * ir + β * jr' + γ * ir + δ) =
    4 * (α * mr * mr + β * mr + γ * mr + δ)
  calc
    (α * ir * jr + β * ir + γ * jr + δ) +
        (α * jr * ir' + β * jr + γ * ir' + δ) +
        (α * ir' * jr' + β * ir' + γ * jr' + δ) +
        (α * jr' * ir + β * jr' + γ * ir + δ)
      = α * (ir' + ir) * (jr' + jr) +
        β * ((ir' + ir) + (jr' + jr)) +
        γ * ((jr' + jr) + (ir' + ir)) + 4 * δ := by ring
    _ = α * (2 * mr) * (2 * mr) +
        β * (2 * mr + 2 * mr) +
        γ * (2 * mr + 2 * mr) + 4 * δ := by rw [hi, hj]
    _ = 4 * (α * mr * mr + β * mr + γ * mr + δ) := by ring

/-- For odd $n$ and a harmonic $n \times n$ matrix $M$, every positive integer power $M^k$
($k \ge 1$) is harmonic and satisfies the rotation-orbit sum identity. -/
theorem IsHarmonic.pow_and_orbitSum {n : ℕ} {R : Type*} [CommSemiring R] (hn : Odd n)
    {M : Matrix (Fin n) (Fin n) R} (hM : IsHarmonic M) {k : ℕ} (hk : 0 < k) :
    IsHarmonic (M ^ k) ∧
      ∀ i j : Fin n, orbitSum (M ^ k) i j = 4 * (M ^ k) (gridCenter hn) (gridCenter hn) := by
  have hpow := isHarmonic_pow hM hk
  exact ⟨hpow, fun i j ↦ hpow.orbitSum_eq hn i j⟩

/-- Main theorem on powers of the natural square: for any positive odd integer $n$ and any
positive integer $\ell$, every rotation-orbit sum of $\mathbf{A}_n^\ell$ equals four times its
center entry $(\mathbf{A}_n^\ell)_{m,m}$. -/
theorem naturalSquare_pow_orbitSum (n : ℕ) (R : Type*) [CommSemiring R] (hn : Odd n)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (i j : Fin n) :
    orbitSum (naturalSquare n R ^ ℓ) i j =
      4 * (naturalSquare n R ^ ℓ) (gridCenter hn) (gridCenter hn) :=
  (isHarmonic_naturalSquare_pow n R hℓ).orbitSum_eq hn i j

/-! ### Concentric Square Rings $C_k$ and Mean-Value Property -/

private lemma odd_pos {n : ℕ} (hn : Odd n) : 0 < n := by
  rcases hn with ⟨t, rfl⟩
  omega

private def squarePoint1 (n k : ℕ) (hn : Odd n) (hkm : k ≤ (n - 1) / 2) (r : ℕ)
    (hr : r < 2 * k) : Fin n × Fin n :=
  have := odd_pos hn
  (⟨(n - 1) / 2 - k + r, by omega⟩, ⟨(n - 1) / 2 - k, by omega⟩)

private def squarePoint2 (n k : ℕ) (hn : Odd n) (hkm : k ≤ (n - 1) / 2) (r : ℕ)
    (hr : r < 2 * k) : Fin n × Fin n :=
  have := odd_pos hn
  (⟨(n - 1) / 2 + k, by omega⟩, ⟨(n - 1) / 2 - k + r, by omega⟩)

private def squarePoint3 (n k : ℕ) (hn : Odd n) (hkm : k ≤ (n - 1) / 2) (r : ℕ)
    (hr : r < 2 * k) : Fin n × Fin n :=
  have := odd_pos hn
  have _ := hr
  (⟨(n - 1) / 2 + k - r, by omega⟩, ⟨(n - 1) / 2 + k, by omega⟩)

private def squarePoint4 (n k : ℕ) (hn : Odd n) (hkm : k ≤ (n - 1) / 2) (r : ℕ) :
    Fin n × Fin n :=
  have := odd_pos hn
  (⟨(n - 1) / 2 - k, by omega⟩, ⟨(n - 1) / 2 + k - r, by omega⟩)

/-- First side $C_{k,1} = \{(m - k + r, m - k) : 0 \le r \le 2k - 1\}$ of the square ring $C_k$. -/
def squareSide1 (n k : ℕ) (hn : Odd n) (hkm : k ≤ (n - 1) / 2) : Finset (Fin n × Fin n) :=
  (Finset.range (2 * k)).attach.image fun r ↦ squarePoint1 n k hn hkm r.1 (Finset.mem_range.mp r.2)

/-- Second side $C_{k,2} = \{(m + k, m - k + r) : 0 \le r \le 2k - 1\}$ of the square ring $C_k$. -/
def squareSide2 (n k : ℕ) (hn : Odd n) (hkm : k ≤ (n - 1) / 2) : Finset (Fin n × Fin n) :=
  (Finset.range (2 * k)).attach.image fun r ↦ squarePoint2 n k hn hkm r.1 (Finset.mem_range.mp r.2)

/-- Third side $C_{k,3} = \{(m + k - r, m + k) : 0 \le r \le 2k - 1\}$ of the square ring $C_k$. -/
def squareSide3 (n k : ℕ) (hn : Odd n) (hkm : k ≤ (n - 1) / 2) : Finset (Fin n × Fin n) :=
  (Finset.range (2 * k)).attach.image fun r ↦ squarePoint3 n k hn hkm r.1 (Finset.mem_range.mp r.2)

/-- Fourth side $C_{k,4} = \{(m - k, m + k - r) : 0 \le r \le 2k - 1\}$ of the square ring $C_k$. -/
def squareSide4 (n k : ℕ) (hn : Odd n) (hkm : k ≤ (n - 1) / 2) : Finset (Fin n × Fin n) :=
  (Finset.range (2 * k)).attach.image fun r ↦ squarePoint4 n k hn hkm r.1

/-- The concentric square ring $C_k = C_{k,1} \cup C_{k,2} \cup C_{k,3} \cup C_{k,4}$ at
$\ell^\infty$-distance $k$ ($1 \le k \le (n - 1) / 2$) from the center $(m, m)$. -/
def squareRing (n k : ℕ) (hn : Odd n) (hkm : k ≤ (n - 1) / 2) : Finset (Fin n × Fin n) :=
  squareSide1 n k hn hkm ∪ squareSide2 n k hn hkm ∪
    squareSide3 n k hn hkm ∪ squareSide4 n k hn hkm

private lemma squareSide1_card (n k : ℕ) (hn : Odd n) (hkm : k ≤ (n - 1) / 2) :
    (squareSide1 n k hn hkm).card = 2 * k := by
  unfold squareSide1
  rw [Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
  intro a b h
  ext
  have := congrArg (fun p ↦ p.1.1) h
  simp only [squarePoint1] at this
  omega

private lemma squareSide2_card (n k : ℕ) (hn : Odd n) (hkm : k ≤ (n - 1) / 2) :
    (squareSide2 n k hn hkm).card = 2 * k := by
  unfold squareSide2
  rw [Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
  intro a b h
  ext
  have := congrArg (fun p ↦ p.2.1) h
  simp only [squarePoint2] at this
  omega

private lemma squareSide3_card (n k : ℕ) (hn : Odd n) (hkm : k ≤ (n - 1) / 2) :
    (squareSide3 n k hn hkm).card = 2 * k := by
  unfold squareSide3
  rw [Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
  intro a b h
  ext
  have h1 := congrArg (fun p ↦ p.1.1) h
  have ha := Finset.mem_range.mp a.2
  have hb := Finset.mem_range.mp b.2
  simp only [squarePoint3] at h1
  omega

private lemma squareSide4_card (n k : ℕ) (hn : Odd n) (hkm : k ≤ (n - 1) / 2) :
    (squareSide4 n k hn hkm).card = 2 * k := by
  unfold squareSide4
  rw [Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
  intro a b h
  ext
  have h2 := congrArg (fun p ↦ p.2.1) h
  have ha := Finset.mem_range.mp a.2
  have hb := Finset.mem_range.mp b.2
  simp only [squarePoint4] at h2
  omega

private lemma squareSide_disjoints (n k : ℕ) (hn : Odd n) (hk1 : 1 ≤ k) (hkm : k ≤ (n - 1) / 2) :
    Disjoint (squareSide1 n k hn hkm) (squareSide2 n k hn hkm) ∧
    Disjoint (squareSide1 n k hn hkm ∪ squareSide2 n k hn hkm) (squareSide3 n k hn hkm) ∧
    Disjoint (squareSide1 n k hn hkm ∪ squareSide2 n k hn hkm ∪ squareSide3 n k hn hkm)
      (squareSide4 n k hn hkm) := by
  simp only [Finset.disjoint_left, Finset.mem_union, squareSide1, squareSide2,
    squareSide3, squareSide4, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_range]
  refine ⟨?_, ?_, ?_⟩
  · rintro p ⟨r₁, hr₁, rfl⟩ ⟨r₂, hr₂, h⟩
    have := congrArg (fun q ↦ q.1.1) h
    simp only [squarePoint1, squarePoint2] at this
    omega
  · rintro p (⟨r₁, hr₁, rfl⟩ | ⟨r₁, hr₁, rfl⟩) ⟨r₂, hr₂, h⟩
    · have := congrArg (fun q ↦ q.2.1) h
      simp only [squarePoint1, squarePoint3] at this
      omega
    · have := congrArg (fun q ↦ q.2.1) h
      simp only [squarePoint2, squarePoint3] at this
      omega
  · rintro p ((⟨r₁, hr₁, rfl⟩ | ⟨r₁, hr₁, rfl⟩) | ⟨r₁, hr₁, rfl⟩) ⟨r₂, hr₂, h⟩
    · have := congrArg (fun q ↦ q.2.1) h
      simp only [squarePoint1, squarePoint4] at this
      omega
    · have := congrArg (fun q ↦ q.1.1) h
      simp only [squarePoint2, squarePoint4] at this
      omega
    · have := congrArg (fun q ↦ q.1.1) h
      simp only [squarePoint3, squarePoint4] at this
      omega

/-- Cardinality of the concentric square ring $C_k$: $|C_k| = 8k$ for $1 \le k \le (n - 1) / 2$. -/
theorem card_squareRing (n k : ℕ) (hn : Odd n) (hk1 : 1 ≤ k) (hkm : k ≤ (n - 1) / 2) :
    (squareRing n k hn hkm).card = 8 * k := by
  obtain ⟨hd12, hd123, hd1234⟩ := squareSide_disjoints n k hn hk1 hkm
  unfold squareRing
  rw [Finset.card_union_of_disjoint hd1234,
    Finset.card_union_of_disjoint hd123,
    Finset.card_union_of_disjoint hd12,
    squareSide1_card, squareSide2_card, squareSide3_card, squareSide4_card]
  ring

private lemma squarePoint_rotCW (n k : ℕ) (hn : Odd n) (hkm : k ≤ (n - 1) / 2) (r : ℕ)
    (hr : r < 2 * k) :
    rotCW (squarePoint1 n k hn hkm r hr) = squarePoint4 n k hn hkm r ∧
    rotCW (rotCW (squarePoint1 n k hn hkm r hr)) = squarePoint3 n k hn hkm r hr ∧
    rotCW (rotCW (rotCW (squarePoint1 n k hn hkm r hr))) = squarePoint2 n k hn hkm r hr := by
  have hm2 : 2 * ((n - 1) / 2) = n - 1 := by
    rcases hn with ⟨t, rfl⟩
    omega
  refine ⟨?_, ?_, ?_⟩
  · ext
    · simp [rotCW, squarePoint1, squarePoint4]
    · simp [rotCW, squarePoint1, squarePoint4]; omega
  · rw [rotCW_pow_two]
    ext
    · simp [squarePoint1, squarePoint3]; omega
    · simp [squarePoint1, squarePoint3]; omega
  · rw [rotCW_pow_three]
    ext
    · simp [squarePoint1, squarePoint2]; omega
    · simp [squarePoint1, squarePoint2]

/-- Sum of entries of a harmonic matrix over the concentric square ring $C_k$:
$\sum_{(i, j) \in C_k} M_{i,j} = 8 k M_{m,m}$. -/
theorem IsHarmonic.sum_squareRing {n k : ℕ} {R : Type*} [CommSemiring R] (hn : Odd n)
    (hk1 : 1 ≤ k) (hkm : k ≤ (n - 1) / 2) {M : Matrix (Fin n) (Fin n) R} (hM : IsHarmonic M) :
    ∑ p ∈ squareRing n k hn hkm, M p.1 p.2 =
      (8 * k : ℕ) * M (gridCenter hn) (gridCenter hn) := by
  obtain ⟨hd12, hd123, hd1234⟩ := squareSide_disjoints n k hn hk1 hkm
  unfold squareRing
  rw [Finset.sum_union hd1234, Finset.sum_union hd123, Finset.sum_union hd12]
  have hs1 : ∑ p ∈ squareSide1 n k hn hkm, M p.1 p.2 =
      ∑ r ∈ (Finset.range (2 * k)).attach,
        M (squarePoint1 n k hn hkm r.1 (Finset.mem_range.mp r.2)).1
          (squarePoint1 n k hn hkm r.1 (Finset.mem_range.mp r.2)).2 := by
    unfold squareSide1
    rw [Finset.sum_image]
    intro a _ b _ h
    ext
    have := congrArg (fun p ↦ p.1.1) h
    simp only [squarePoint1] at this
    omega
  have hs2 : ∑ p ∈ squareSide2 n k hn hkm, M p.1 p.2 =
      ∑ r ∈ (Finset.range (2 * k)).attach,
        M (squarePoint2 n k hn hkm r.1 (Finset.mem_range.mp r.2)).1
          (squarePoint2 n k hn hkm r.1 (Finset.mem_range.mp r.2)).2 := by
    unfold squareSide2
    rw [Finset.sum_image]
    intro a _ b _ h
    ext
    have := congrArg (fun p ↦ p.2.1) h
    simp only [squarePoint2] at this
    omega
  have hs3 : ∑ p ∈ squareSide3 n k hn hkm, M p.1 p.2 =
      ∑ r ∈ (Finset.range (2 * k)).attach,
        M (squarePoint3 n k hn hkm r.1 (Finset.mem_range.mp r.2)).1
          (squarePoint3 n k hn hkm r.1 (Finset.mem_range.mp r.2)).2 := by
    unfold squareSide3
    rw [Finset.sum_image]
    intro a _ b _ h
    ext
    have h1 := congrArg (fun p ↦ p.1.1) h
    have ha := Finset.mem_range.mp a.2
    have hb := Finset.mem_range.mp b.2
    simp only [squarePoint3] at h1
    omega
  have hs4 : ∑ p ∈ squareSide4 n k hn hkm, M p.1 p.2 =
      ∑ r ∈ (Finset.range (2 * k)).attach,
        M (squarePoint4 n k hn hkm r.1).1 (squarePoint4 n k hn hkm r.1).2 := by
    unfold squareSide4
    rw [Finset.sum_image]
    intro a _ b _ h
    ext
    have h2 := congrArg (fun p ↦ p.2.1) h
    have ha := Finset.mem_range.mp a.2
    have hb := Finset.mem_range.mp b.2
    simp only [squarePoint4] at h2
    omega
  rw [hs1, hs2, hs3, hs4, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  have hterm : ∀ r : { x // x ∈ Finset.range (2 * k) },
      M (squarePoint1 n k hn hkm r.1 (Finset.mem_range.mp r.2)).1
        (squarePoint1 n k hn hkm r.1 (Finset.mem_range.mp r.2)).2 +
      M (squarePoint2 n k hn hkm r.1 (Finset.mem_range.mp r.2)).1
        (squarePoint2 n k hn hkm r.1 (Finset.mem_range.mp r.2)).2 +
      M (squarePoint3 n k hn hkm r.1 (Finset.mem_range.mp r.2)).1
        (squarePoint3 n k hn hkm r.1 (Finset.mem_range.mp r.2)).2 +
      M (squarePoint4 n k hn hkm r.1).1 (squarePoint4 n k hn hkm r.1).2 =
      4 * M (gridCenter hn) (gridCenter hn) := by
    intro r
    obtain ⟨hr4, hr3, hr2⟩ := squarePoint_rotCW n k hn hkm r.1 (Finset.mem_range.mp r.2)
    let p := squarePoint1 n k hn hkm r.1 (Finset.mem_range.mp r.2)
    have horb := hM.orbitSum_eq hn p.1 p.2
    rw [orbitSum_eq_rotCW] at horb
    change M p.1 p.2 + M (squarePoint2 n k hn hkm r.1 (Finset.mem_range.mp r.2)).1
        (squarePoint2 n k hn hkm r.1 (Finset.mem_range.mp r.2)).2 +
      M (squarePoint3 n k hn hkm r.1 (Finset.mem_range.mp r.2)).1
        (squarePoint3 n k hn hkm r.1 (Finset.mem_range.mp r.2)).2 +
      M (squarePoint4 n k hn hkm r.1).1 (squarePoint4 n k hn hkm r.1).2 = _
    rw [← hr2, ← hr3, ← hr4]
    calc
      M p.1 p.2 + M (rotCW (rotCW (rotCW p))).1 (rotCW (rotCW (rotCW p))).2 +
          M (rotCW (rotCW p)).1 (rotCW (rotCW p)).2 + M (rotCW p).1 (rotCW p).2
        = M p.1 p.2 + M (rotCW p).1 (rotCW p).2 +
          M (rotCW (rotCW p)).1 (rotCW (rotCW p)).2 +
          M (rotCW (rotCW (rotCW p))).1 (rotCW (rotCW (rotCW p))).2 := by ac_rfl
      _ = 4 * M (gridCenter hn) (gridCenter hn) := horb
  simp_rw [hterm, Finset.sum_const, Finset.card_attach, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-- Mean-value property over the concentric square ring $C_k$: for an odd $n \times n$ harmonic
matrix $M$ over a field $K$ of characteristic zero and $1 \le k \le (n - 1) / 2$,
$\frac{1}{8k} \sum_{(i, j) \in C_k} M_{i,j} = M_{m,m}$. -/
theorem IsHarmonic.mean_squareRing {n k : ℕ} {K : Type*} [Field K] [CharZero K] (hn : Odd n)
    (hk1 : 1 ≤ k) (hkm : k ≤ (n - 1) / 2) {M : Matrix (Fin n) (Fin n) K} (hM : IsHarmonic M) :
    (1 / (8 * (k : K))) * ∑ p ∈ squareRing n k hn hkm, M p.1 p.2 =
      M (gridCenter hn) (gridCenter hn) := by
  rw [hM.sum_squareRing hn hk1 hkm]
  have hk0 : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hk0]

end Papers.arxiv_2609_05551
