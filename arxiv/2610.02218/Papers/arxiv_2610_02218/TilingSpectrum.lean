module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hu Tan, Ying Zhang, "Fuglede's Conjecture
   for Cyclic Groups of Square-free Order", arXiv:2610.02218, https://arxiv.org/abs/2610.02218.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Squarefree
public import Papers.arxiv_2610_02218.Defs

import PaperLib.Combinatorics.IntegerTiling.SubgroupReduction
import Mathlib.Tactic.FinCases

/-!
# Oddness Sharpness, Finite Dilation, Tiling Transversals, and Canonical Spectra

This module develops the parity counterexample for block-matrix rigidity at $P = 2$, Tijdeman's
finite dilation lemma for cyclic tilings, the tiling-to-transversal implication `(2) => (3)` for
square-free cyclic groups, and the transversal-to-spectral-and-tiling implications
`(3) => (1) & (2)` with explicit subgroup complements $m \mathbb{Z}_N$ and spectra
$(N / m) \{0, \dots, m - 1\}$, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_02218.exists_block_matrix_rigidity_counterexample_two`,
  `Papers.arxiv_2610_02218.exists_block_matrix_rigidity_counterexample_two_of_cyclotomic`:
  explicit $3 \times 3$ counterexample at $P = 2$, $m = 3$ showing that the oddness hypothesis in
  block-matrix rigidity is sharp.
* `Papers.arxiv_2610_02218.finite_dilation`,
  `Papers.arxiv_2610_02218.finite_dilation_coprime`,
  `Papers.arxiv_2610_02218.finite_dilation_card`: Tijdeman's finite dilation lemma on
  $\mathbb{Z}/N\mathbb{Z}$ for prime and coprime multipliers.
* `Papers.arxiv_2610_02218.coprime_div_of_squarefree_of_dvd`,
  `Papers.arxiv_2610_02218.mul_div_eq_iff_castHom_eq`,
  `Papers.arxiv_2610_02218.bijOn_castHom_of_injOn_of_card_eq`,
  `Papers.arxiv_2610_02218.dvd_and_bijOn_castHom_of_tilesCyclic`,
  `Papers.arxiv_2610_02218.image_div_eq_subgroupMultiples_of_tilesCyclic`: the square-free
  tiling-to-transversal implication `(2) => (3)` and identification of the $(N / m)$-dilated tile
  with $(N / m)\mathbb{Z}_N$.
* `Papers.arxiv_2610_02218.subgroupMultiples_eq_image_range`,
  `Papers.arxiv_2610_02218.mem_subgroupMultiples_iff_castHom_eq_zero`,
  `Papers.arxiv_2610_02218.card_subgroupMultiples`,
  `Papers.arxiv_2610_02218.isTiling_subgroupMultiples_of_bijOn_castHom`,
  `Papers.arxiv_2610_02218.tilesCyclic_of_bijOn_castHom`,
  `Papers.arxiv_2610_02218.isCyclicSpectralPair_standardCyclicSpectrum_of_bijOn_castHom`,
  `Papers.arxiv_2610_02218.isCyclicSpectral_of_bijOn_castHom`,
  `Papers.arxiv_2610_02218.tilesCyclic_iff_exists_dvd_bijOn_castHom`: explicit cardinality and
  kernel characterization of $m\mathbb{Z}_N$, the implication `(3) => (1) & (2)`, and the
  equivalence `(2) <-> (3)` for square-free $N$.
* `Papers.arxiv_2610_02218.exists_nondegenerate_transversal_tiling_spectrum_zmod_thirty`:
  concrete non-degenerate witness on $\mathbb{Z}/30\mathbb{Z}$ exercising transversal tiling,
  coprime dilation, and explicit canonical spectrum.

## Source correspondence

* `Squarefree_Cyclic_Fuglede_for_Advances_2026-09-10.tex`:
  * Section 2, `\label{rem:two}` (lines 464–469):
    `Papers.arxiv_2610_02218.exists_block_matrix_rigidity_counterexample_two`.
  * Section 3, `\label{lem:dilation}` (lines 534–562): `Papers.arxiv_2610_02218.finite_dilation`.
  * Section 3, proof of `\label{thm:main}`, `(2) => (3)` (lines 568–580):
    `Papers.arxiv_2610_02218.dvd_and_bijOn_castHom_of_tilesCyclic`.
  * Section 3, proof of `\label{thm:main}`, `(3) => (1) & (2)` (lines 581–594):
    `Papers.arxiv_2610_02218.card_subgroupMultiples`,
    `Papers.arxiv_2610_02218.isTiling_subgroupMultiples_of_bijOn_castHom`,
    `Papers.arxiv_2610_02218.isCyclicSpectralPair_standardCyclicSpectrum_of_bijOn_castHom`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2610_02218

/-! ### 1. Sharpness of oddness in block-matrix rigidity at $P = 2$ -/

section ParityCounterexample

private def counterexampleBlk : Fin 3 → Bool :=
  fun i ↦ decide (i.1 = 2)

private def counterexampleD0Int : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    if i.1 < 2 ∧ j.1 < 2 then 1 else if i = j then 1 else 0

private def counterexampleD1Int : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    if i.1 < 2 ∧ j.1 < 2 then (if i = j then 2 else -1) else if i = j then 2 else 0

private def counterexampleDInt : Fin 2 → Matrix (Fin 3) (Fin 3) ℤ
  | 0 => counterexampleD0Int
  | 1 => counterexampleD1Int

private def counterexampleBInt : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    if counterexampleBlk i = counterexampleBlk j then 0 else 1

private lemma counterexampleDInt_diag (j : Fin 2) (a₁ a₂ : Fin 3)
    (hne : counterexampleBlk a₁ ≠ counterexampleBlk a₂) :
    counterexampleDInt j a₁ a₂ = 0 := by
  fin_cases j <;> fin_cases a₁ <;> fin_cases a₂ <;>
    simp_all [counterexampleBlk, counterexampleDInt, counterexampleD0Int, counterexampleD1Int]

private lemma counterexampleBInt_off (a₁ a₂ : Fin 3)
    (heq : counterexampleBlk a₁ = counterexampleBlk a₂) :
    counterexampleBInt a₁ a₂ = 0 := by
  fin_cases a₁ <;> fin_cases a₂ <;> simp_all [counterexampleBlk, counterexampleBInt]

private lemma counterexampleDInt_sum :
    ∑ j : Fin 2, counterexampleDInt j = (3 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
  ext i k
  rw [Matrix.sum_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases k <;>
    simp [counterexampleDInt, counterexampleD0Int, counterexampleD1Int]

private lemma counterexampleDInt_add_BInt_sq (j : Fin 2) :
    (counterexampleDInt j + counterexampleBInt) * (counterexampleDInt j + counterexampleBInt) =
      (3 : ℤ) • (counterexampleDInt j + counterexampleBInt) := by
  ext i k
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases j <;> fin_cases i <;> fin_cases k <;>
    simp [counterexampleBlk, counterexampleDInt, counterexampleD0Int, counterexampleD1Int,
      counterexampleBInt]

private lemma counterexampleBInt_entry_zero_two : counterexampleBInt 0 2 = 1 := by
  decide

/-- Counterexample at $P = 2$, $m = 3$ over $\mathbb{Z}[\zeta_n]$ for any $n$: block-diagonal
matrices $D_0, D_1$ and a nonzero off-diagonal block matrix $B$ satisfy $\sum_j D_j = 3 I_3$ and
$(D_j + B)^2 = 3 (D_j + B)$, demonstrating why oddness of $P$ is essential in block-matrix
rigidity. -/
theorem exists_block_matrix_rigidity_counterexample_two_of_cyclotomic (n : ℕ) :
    ∃ (blk : Fin 3 → Bool)
      (D : Fin 2 → Matrix (Fin 3) (Fin 3) (cyclotomicIntRing n))
      (B : Matrix (Fin 3) (Fin 3) (cyclotomicIntRing n)),
      (∀ j a₁ a₂, blk a₁ ≠ blk a₂ → D j a₁ a₂ = 0) ∧
      (∀ a₁ a₂, blk a₁ = blk a₂ → B a₁ a₂ = 0) ∧
      (∑ j : Fin 2, D j =
        (3 : cyclotomicIntRing n) • (1 : Matrix (Fin 3) (Fin 3) (cyclotomicIntRing n))) ∧
      (∀ j : Fin 2, (D j + B) * (D j + B) = (3 : cyclotomicIntRing n) • (D j + B)) ∧
      B ≠ 0 := by
  let φ : ℤ →+* cyclotomicIntRing n := Int.castRingHom (cyclotomicIntRing n)
  let D : Fin 2 → Matrix (Fin 3) (Fin 3) (cyclotomicIntRing n) :=
    fun j ↦ φ.mapMatrix (counterexampleDInt j)
  let B : Matrix (Fin 3) (Fin 3) (cyclotomicIntRing n) := φ.mapMatrix counterexampleBInt
  have hsmul : ∀ X : Matrix (Fin 3) (Fin 3) (cyclotomicIntRing n),
      (3 : cyclotomicIntRing n) • X = 3 • X := fun X ↦ by
    ext i k
    simp [smul_eq_mul]
  refine ⟨counterexampleBlk, D, B, ?_, ?_, ?_, ?_, ?_⟩
  · intro j a₁ a₂ hne
    change φ (counterexampleDInt j a₁ a₂) = 0
    rw [counterexampleDInt_diag j a₁ a₂ hne, map_zero]
  · intro a₁ a₂ heq
    change φ (counterexampleBInt a₁ a₂) = 0
    rw [counterexampleBInt_off a₁ a₂ heq, map_zero]
  · have hsum : ∑ j : Fin 2, φ.mapMatrix (counterexampleDInt j) =
        φ.mapMatrix (∑ j : Fin 2, counterexampleDInt j) :=
      (map_sum φ.mapMatrix _ _).symm
    rw [show (∑ j : Fin 2, D j) = ∑ j : Fin 2, φ.mapMatrix (counterexampleDInt j) from rfl, hsum,
      counterexampleDInt_sum, show (3 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) =
        3 • (1 : Matrix (Fin 3) (Fin 3) ℤ) from rfl,
      map_nsmul, map_one, hsmul]
  · intro j
    have hmul : (φ.mapMatrix (counterexampleDInt j) + φ.mapMatrix counterexampleBInt) *
          (φ.mapMatrix (counterexampleDInt j) + φ.mapMatrix counterexampleBInt) =
        φ.mapMatrix ((counterexampleDInt j + counterexampleBInt) *
          (counterexampleDInt j + counterexampleBInt)) := by
      rw [← map_add, ← map_mul]
    have hrhs : φ.mapMatrix ((3 : ℤ) • (counterexampleDInt j + counterexampleBInt)) =
        (3 : cyclotomicIntRing n) •
          (φ.mapMatrix (counterexampleDInt j) + φ.mapMatrix counterexampleBInt) := by
      rw [show (3 : ℤ) • (counterexampleDInt j + counterexampleBInt) =
          3 • (counterexampleDInt j + counterexampleBInt) from rfl,
        map_nsmul, map_add, hsmul]
    change (φ.mapMatrix (counterexampleDInt j) + φ.mapMatrix counterexampleBInt) *
        (φ.mapMatrix (counterexampleDInt j) + φ.mapMatrix counterexampleBInt) = _
    rw [hmul, counterexampleDInt_add_BInt_sq j, hrhs]
  · intro hB0
    have h02 : B 0 2 = 0 := by rw [hB0]; rfl
    have h1 : B 0 2 = (1 : cyclotomicIntRing n) := by
      change φ (counterexampleBInt 0 2) = 1
      rw [counterexampleBInt_entry_zero_two, map_one]
    exact one_ne_zero (h1.symm.trans h02)

/-- Explicit counterexample to block-matrix rigidity when $P = 2$, $n = 1$, and $m = 3$
(`Nat.Prime 2` and `¬ 2 ∣ 3`): there exist a block partition `blk : Fin 3 → Bool`, block-diagonal
matrices `D : Fin 2 → Matrix (Fin 3) (Fin 3) (cyclotomicIntRing 1)`, and a nonzero matrix `B` with
zero diagonal blocks satisfying $\sum_{j=0}^{1} D_j = 3 I_3$ and $(D_j + B)^2 = 3 (D_j + B)$. -/
theorem exists_block_matrix_rigidity_counterexample_two :
    ∃ (blk : Fin 3 → Bool)
      (D : Fin 2 → Matrix (Fin 3) (Fin 3) (cyclotomicIntRing 1))
      (B : Matrix (Fin 3) (Fin 3) (cyclotomicIntRing 1)),
      (∀ j a₁ a₂, blk a₁ ≠ blk a₂ → D j a₁ a₂ = 0) ∧
      (∀ a₁ a₂, blk a₁ = blk a₂ → B a₁ a₂ = 0) ∧
      (∑ j : Fin 2, D j =
        (3 : cyclotomicIntRing 1) • (1 : Matrix (Fin 3) (Fin 3) (cyclotomicIntRing 1))) ∧
      (∀ j : Fin 2, (D j + B) * (D j + B) = (3 : cyclotomicIntRing 1) • (D j + B)) ∧
      B ≠ 0 :=
  exists_block_matrix_rigidity_counterexample_two_of_cyclotomic 1

end ParityCounterexample

/-! ### 2. Tijdeman's finite dilation lemma on $\mathbb{Z}/N\mathbb{Z}$ -/

section FiniteDilation

/-- Finite dilation for cyclic tilings: if $C \oplus D = \mathbb{Z}/N\mathbb{Z}$ ($N \ne 0$)
with $|C| = k$ and $r$ is a prime not dividing $k$, then multiplication by $r$ is injective on $C$
and $r C \oplus D = \mathbb{Z}/N\mathbb{Z}$. -/
theorem finite_dilation {N k r : ℕ} [NeZero N] {C D : Finset (ZMod N)}
    (htil : ZMod.IsTiling C D) (hk : C.card = k) (hr : Nat.Prime r) (hrk : ¬ r ∣ k) :
    Set.InjOn (fun c : ZMod N ↦ (r : ZMod N) * c) (C : Set (ZMod N)) ∧
      ZMod.IsTiling (C.image (fun c : ZMod N ↦ (r : ZMod N) * c)) D := by
  have hcop : Nat.Coprime r C.card := hk ▸ hr.coprime_iff_not_dvd.mpr hrk
  exact ⟨htil.injOn_dilateSetNat_left hcop, htil.dilateSetNat_left hcop⟩

/-- Iterated finite dilation for a multiplier $b \in \mathbb{N}$ coprime to $|C| = k$: if
$C \oplus D = \mathbb{Z}/N\mathbb{Z}$ ($N \ne 0$), then multiplication by $b$ is injective on $C$
and $b C \oplus D = \mathbb{Z}/N\mathbb{Z}$. -/
theorem finite_dilation_coprime {N k b : ℕ} [NeZero N] {C D : Finset (ZMod N)}
    (htil : ZMod.IsTiling C D) (hk : C.card = k) (hcop : Nat.Coprime b k) :
    Set.InjOn (fun c : ZMod N ↦ (b : ZMod N) * c) (C : Set (ZMod N)) ∧
      ZMod.IsTiling (C.image (fun c : ZMod N ↦ (b : ZMod N) * c)) D := by
  have hcopC : Nat.Coprime b C.card := hk ▸ hcop
  exact ⟨htil.injOn_dilateSetNat_left hcopC, htil.dilateSetNat_left hcopC⟩

/-- Dilation by a prime $r \nmid |C|$ preserves the cardinality of a cyclic tile $C$. -/
theorem finite_dilation_card {N k r : ℕ} [NeZero N] {C D : Finset (ZMod N)}
    (htil : ZMod.IsTiling C D) (hk : C.card = k) (hr : Nat.Prime r) (hrk : ¬ r ∣ k) :
    (C.image (fun c : ZMod N ↦ (r : ZMod N) * c)).card = k := by
  rw [Finset.card_image_of_injOn (finite_dilation htil hk hr hrk).1, hk]

end FiniteDilation

/-! ### 3. Square-free cyclic tilings are complete residue transversals -/

section TilingToTransversal

/-- If $N$ is square-free and $m \mid N$, then $N / m$ and $m$ are coprime. -/
theorem coprime_div_of_squarefree_of_dvd {N m : ℕ} (hsq : Squarefree N) (hdiv : m ∣ N) :
    Nat.Coprime (N / m) m := by
  have hdvd : Nat.gcd (N / m) m * Nat.gcd (N / m) m ∣ N := by
    conv_rhs => rw [← Nat.div_mul_cancel hdiv]
    exact mul_dvd_mul (Nat.gcd_dvd_left (N / m) m) (Nat.gcd_dvd_right (N / m) m)
  exact Nat.isUnit_iff.mp (hsq (Nat.gcd (N / m) m) hdvd)

/-- When $m \mid N$ ($N \ne 0$), two elements $a_1, a_2 \in \mathbb{Z}/N\mathbb{Z}$ have equal
$(N / m)$-dilations in $\mathbb{Z}/N\mathbb{Z}$ if and only if they have the same residue modulo
$m$. -/
theorem mul_div_eq_iff_castHom_eq {N m : ℕ} [NeZero N] (hdiv : m ∣ N) (a₁ a₂ : ZMod N) :
    ((N / m : ℕ) : ZMod N) * a₁ = ((N / m : ℕ) : ZMod N) * a₂ ↔
      ZMod.castHom hdiv (ZMod m) a₁ = ZMod.castHom hdiv (ZMod m) a₂ := by
  have hq_pos : 0 < N / m := by
    have hmul : (N / m) * m = N := Nat.div_mul_cancel hdiv
    exact Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hmul; exact NeZero.ne N hmul.symm
  have hcast_eq : ∀ a : ZMod N,
      ((N / m : ℕ) : ZMod N) * a = (((N / m) * a.val : ℕ) : ZMod N) := fun a ↦ by
    conv_lhs => rw [← ZMod.natCast_zmod_val a, ← Nat.cast_mul]
  rw [hcast_eq a₁, hcast_eq a₂, ZMod.natCast_eq_natCast_iff, Nat.ModEq,
    ← ZMod.natCast_val_eq_castHom hdiv, ← ZMod.natCast_val_eq_castHom hdiv,
    ZMod.natCast_eq_natCast_iff, Nat.ModEq]
  have hN_mul : (N / m) * m = N := Nat.div_mul_cancel hdiv
  have hmod_mul : ∀ v : ℕ, ((N / m) * v) % N = (N / m) * (v % m) := fun v ↦ by
    conv_lhs => arg 2; rw [← hN_mul]
    exact Nat.mul_mod_mul_left (N / m) v m
  rw [hmod_mul a₁.val, hmod_mul a₂.val]
  exact ⟨fun h ↦ Nat.eq_of_mul_eq_mul_left hq_pos h, fun h ↦ congrArg ((N / m) * ·) h⟩

/-- Any subset $A \subseteq \mathbb{Z}/N\mathbb{Z}$ of cardinality $m \mid N$ on which reduction
modulo $m$ is injective maps bijectively onto $\mathbb{Z}/m\mathbb{Z}$. -/
theorem bijOn_castHom_of_injOn_of_card_eq {N m : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hm : A.card = m) (hdiv : m ∣ N)
    (hinj : Set.InjOn (ZMod.castHom hdiv (ZMod m)) (A : Set (ZMod N))) :
    Set.BijOn (ZMod.castHom hdiv (ZMod m)) (A : Set (ZMod N)) Set.univ := by
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hdiv (NeZero.pos N)
  have : NeZero m := ⟨hm_pos.ne'⟩
  refine ⟨Set.mapsTo_univ _ _, hinj, fun u _ ↦ ?_⟩
  have himg : A.image (ZMod.castHom hdiv (ZMod m)) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_image_of_injOn hinj, hm, ZMod.card]
  have hu : u ∈ A.image (ZMod.castHom hdiv (ZMod m)) := himg ▸ Finset.mem_univ u
  rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
  exact ⟨a, ha, rfl⟩

/-- If $N \ge 1$ is square-free and $A \subseteq \mathbb{Z}/N\mathbb{Z}$ of cardinality $m$ tiles
$\mathbb{Z}/N\mathbb{Z}$, then $m \mid N$ and reduction modulo $m$ maps $A$ bijectively onto
$\mathbb{Z}/m\mathbb{Z}$. -/
theorem dvd_and_bijOn_castHom_of_tilesCyclic {N m : ℕ} [NeZero N] (hsq : Squarefree N)
    {A : Finset (ZMod N)} (hm : A.card = m) (htil : TilesCyclic A) :
    ∃ hdiv : m ∣ N, Set.BijOn (ZMod.castHom hdiv (ZMod m)) (A : Set (ZMod N)) Set.univ := by
  obtain ⟨B, hAB⟩ := tilesCyclic_iff.mp htil
  have hdiv : m ∣ N := ⟨B.card, by rw [← hm, hAB.card_mul_card]⟩
  have hcop : Nat.Coprime (N / m) A.card := hm.symm ▸ coprime_div_of_squarefree_of_dvd hsq hdiv
  have hinj_mul : Set.InjOn (fun a : ZMod N ↦ ((N / m : ℕ) : ZMod N) * a) (A : Set (ZMod N)) :=
    hAB.injOn_dilateSetNat_left hcop
  have hinj_cast : Set.InjOn (ZMod.castHom hdiv (ZMod m)) (A : Set (ZMod N)) :=
    fun a₁ ha₁ a₂ ha₂ h ↦ hinj_mul ha₁ ha₂ ((mul_div_eq_iff_castHom_eq hdiv a₁ a₂).mpr h)
  exact ⟨hdiv, bijOn_castHom_of_injOn_of_card_eq hm hdiv hinj_cast⟩

end TilingToTransversal

/-! ### 4. Complete residue transversals give subgroup tilings and explicit spectra -/

section TransversalToTilingAndSpectrum

/-- When $m \mid N$ ($N \ne 0$), `subgroupMultiples N m` is the image of `Finset.range (N / m)`
under $q \mapsto m q \bmod N$. -/
theorem subgroupMultiples_eq_image_range {N m : ℕ} [NeZero N] (hdiv : m ∣ N) :
    subgroupMultiples N m =
      (Finset.range (N / m)).image (fun q : ℕ ↦ ((m * q : ℕ) : ZMod N)) := by
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hdiv (NeZero.pos N)
  have hq_pos : 0 < N / m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hdiv) hm_pos
  ext y
  simp only [mem_subgroupMultiples_iff, Finset.mem_image, Finset.mem_range]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨q, _, hq⟩ ↦ ⟨(q : ZMod N), by simpa [Nat.cast_mul] using hq⟩⟩
  refine ⟨x.val % (N / m), Nat.mod_lt x.val hq_pos, ?_⟩
  rw [← hx]
  have hdecomp : m * x.val = N * (x.val / (N / m)) + m * (x.val % (N / m)) := by
    calc m * x.val = m * ((N / m) * (x.val / (N / m)) + x.val % (N / m)) := by
            rw [Nat.div_add_mod]
      _ = (m * (N / m)) * (x.val / (N / m)) + m * (x.val % (N / m)) := by ring
      _ = N * (x.val / (N / m)) + m * (x.val % (N / m)) := by rw [Nat.mul_div_cancel' hdiv]
  have hcast : ((m * x.val : ℕ) : ZMod N) = ((m * (x.val % (N / m)) : ℕ) : ZMod N) := by
    rw [hdecomp, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  simpa [Nat.cast_mul] using hcast.symm

/-- When $m \mid N$ ($N \ne 0$), membership in `subgroupMultiples N m` is equivalent to lying in the
kernel of `ZMod.castHom hdiv (ZMod m)`. -/
theorem mem_subgroupMultiples_iff_castHom_eq_zero {N m : ℕ} [NeZero N] (hdiv : m ∣ N)
    {y : ZMod N} :
    y ∈ subgroupMultiples N m ↔ ZMod.castHom hdiv (ZMod m) y = 0 := by
  rw [mem_subgroupMultiples_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hy ↦ ?_⟩
  · rw [← hx, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  · rw [← ZMod.natCast_val_eq_castHom hdiv, ZMod.natCast_eq_zero_iff] at hy
    obtain ⟨k, hk⟩ := hy
    refine ⟨(k : ZMod N), ?_⟩
    have hy' : y = ((m * k : ℕ) : ZMod N) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val y, hk]
    simpa [Nat.cast_mul] using hy'.symm

/-- When $m \mid N$ with $0 < m$ and $N \ne 0$, the subgroup `subgroupMultiples N m` has
cardinality $N / m$. -/
theorem card_subgroupMultiples {N m : ℕ} [NeZero N] (hdiv : m ∣ N) (hm_pos : 0 < m) :
    (subgroupMultiples N m).card = N / m := by
  rw [subgroupMultiples_eq_image_range hdiv, Finset.card_image_of_injOn, Finset.card_range]
  intro q₁ hq₁ q₂ hq₂ heq
  dsimp only at heq
  rw [Finset.mem_coe, Finset.mem_range] at hq₁ hq₂
  have hlt₁ : m * q₁ < N := by
    calc m * q₁ < m * (N / m) := Nat.mul_lt_mul_of_pos_left hq₁ hm_pos
      _ = N := Nat.mul_div_cancel' hdiv
  have hlt₂ : m * q₂ < N := by
    calc m * q₂ < m * (N / m) := Nat.mul_lt_mul_of_pos_left hq₂ hm_pos
      _ = N := Nat.mul_div_cancel' hdiv
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
  exact Nat.eq_of_mul_eq_mul_left hm_pos hval

/-- When $N \ge 1$ is square-free and $A \subseteq \mathbb{Z}/N\mathbb{Z}$ of cardinality $m$ tiles
$\mathbb{Z}/N\mathbb{Z}$, for any divisibility witness `hdiv : m ∣ N`, the image of $A$ under
dilation by $N / m$ equals `subgroupMultiples N (N / m)`. -/
theorem image_div_eq_subgroupMultiples_of_tilesCyclic {N m : ℕ} [NeZero N] (hsq : Squarefree N)
    {A : Finset (ZMod N)} (hm : A.card = m) (htil : TilesCyclic A) (hdiv : m ∣ N) :
    A.image (fun a : ZMod N ↦ ((N / m : ℕ) : ZMod N) * a) = subgroupMultiples N (N / m) := by
  obtain ⟨B, hAB⟩ := tilesCyclic_iff.mp htil
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hdiv (NeZero.pos N)
  have hq_pos : 0 < N / m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hdiv) hm_pos
  have hcop : Nat.Coprime (N / m) A.card := hm.symm ▸ coprime_div_of_squarefree_of_dvd hsq hdiv
  have hinj : Set.InjOn (fun a : ZMod N ↦ ((N / m : ℕ) : ZMod N) * a) (A : Set (ZMod N)) :=
    hAB.injOn_dilateSetNat_left hcop
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩
    exact mem_subgroupMultiples_iff.mpr ⟨a, rfl⟩
  · rw [Finset.card_image_of_injOn hinj, hm,
      card_subgroupMultiples (Nat.div_dvd_of_dvd hdiv) hq_pos,
      Nat.div_div_self hdiv (NeZero.ne N)]

/-- If $m \mid N$ ($N \ne 0$) and reduction modulo $m$ maps $A \subseteq \mathbb{Z}/N\mathbb{Z}$
(with $|A| = m$) bijectively onto $\mathbb{Z}/m\mathbb{Z}$, then $A$ tiles
$\mathbb{Z}/N\mathbb{Z}$ with complement `subgroupMultiples N m`. -/
theorem isTiling_subgroupMultiples_of_bijOn_castHom {N m : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hm : A.card = m) (hdiv : m ∣ N)
    (hbij : Set.BijOn (ZMod.castHom hdiv (ZMod m)) (A : Set (ZMod N)) Set.univ) :
    ZMod.IsTiling A (subgroupMultiples N m) := by
  change Function.Bijective (fun p : A × subgroupMultiples N m ↦ p.1.1 + p.2.1)
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hdiv (NeZero.pos N)
  have hinj : Function.Injective (fun p : A × subgroupMultiples N m ↦ p.1.1 + p.2.1) := by
    rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ hsum
    dsimp only at hsum
    have hcast : ZMod.castHom hdiv (ZMod m) a₁ = ZMod.castHom hdiv (ZMod m) a₂ := by
      have hmap := congrArg (ZMod.castHom hdiv (ZMod m)) hsum
      rw [map_add, map_add, (mem_subgroupMultiples_iff_castHom_eq_zero hdiv).mp hb₁,
        (mem_subgroupMultiples_iff_castHom_eq_zero hdiv).mp hb₂, add_zero, add_zero] at hmap
      exact hmap
    have ha_eq : a₁ = a₂ := hbij.injOn ha₁ ha₂ hcast
    subst ha_eq
    have hb_eq : b₁ = b₂ := add_left_cancel hsum
    exact Prod.ext rfl (Subtype.ext hb_eq)
  have hcard : Fintype.card (A × subgroupMultiples N m) = Fintype.card (ZMod N) := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, hm,
      card_subgroupMultiples hdiv hm_pos, Nat.mul_div_cancel' hdiv, ZMod.card]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

/-- If $m \mid N$ ($N \ne 0$) and reduction modulo $m$ maps $A \subseteq \mathbb{Z}/N\mathbb{Z}$
(with $|A| = m$) bijectively onto $\mathbb{Z}/m\mathbb{Z}$, then $A$ tiles
$\mathbb{Z}/N\mathbb{Z}$. -/
theorem tilesCyclic_of_bijOn_castHom {N m : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hm : A.card = m) (hdiv : m ∣ N)
    (hbij : Set.BijOn (ZMod.castHom hdiv (ZMod m)) (A : Set (ZMod N)) Set.univ) :
    TilesCyclic A :=
  ⟨subgroupMultiples N m, isTiling_subgroupMultiples_of_bijOn_castHom hm hdiv hbij⟩

private lemma stdAddChar_cast_div_mul {N m : ℕ} [NeZero N] [NeZero m] (hdiv : m ∣ N)
    (y : ZMod m) :
    ZMod.stdAddChar y = ZMod.stdAddChar (((N / m * y.val : ℕ) : ZMod N)) := by
  let q : ℕ := N / m
  have hq_pos : 0 < q := by
    have hmul : q * m = N := Nat.div_mul_cancel hdiv
    exact Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hmul; exact NeZero.ne N hmul.symm
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have hN_mul : (N : ℂ) = (q : ℂ) * (m : ℂ) := by
    exact_mod_cast (Nat.div_mul_cancel hdiv).symm
  have hcast₁ : y = ((y.val : ℤ) : ZMod m) := by simp
  have hcast₂ : ((q * y.val : ℕ) : ZMod N) = (((q * y.val : ℕ) : ℤ) : ZMod N) := by simp
  conv_lhs => rw [hcast₁]
  change ZMod.stdAddChar ((y.val : ℤ) : ZMod m) = ZMod.stdAddChar ((q * y.val : ℕ) : ZMod N)
  rw [hcast₂, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  calc
    2 * (Real.pi : ℂ) * Complex.I * (y.val : ℂ) / (m : ℂ) =
        (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (y.val : ℂ)) / ((q : ℂ) * (m : ℂ)) :=
      (mul_div_mul_left _ _ hqC).symm
    _ = 2 * (Real.pi : ℂ) * Complex.I * ((q : ℂ) * (y.val : ℂ)) / (N : ℂ) := by
        rw [hN_mul]; ring

private lemma stdAddChar_mul_div_mul {N m : ℕ} [NeZero N] [NeZero m] (hdiv : m ∣ N)
    (a : ZMod N) (j : ℕ) :
    ZMod.stdAddChar (a * (((N / m) * j : ℕ) : ZMod N)) =
      ZMod.stdAddChar (ZMod.castHom hdiv (ZMod m) a * (j : ZMod m)) := by
  let y : ZMod m := ZMod.castHom hdiv (ZMod m) a * (j : ZMod m)
  change _ = ZMod.stdAddChar y
  rw [stdAddChar_cast_div_mul hdiv y]
  congr 1
  have hy_eq : (y.val : ZMod m) = ((a.val * j : ℕ) : ZMod m) := by
    rw [ZMod.natCast_zmod_val]
    simp [y, ← ZMod.natCast_val_eq_castHom hdiv, Nat.cast_mul]
  have hmod_m : y.val % m = (a.val * j) % m :=
    (ZMod.natCast_eq_natCast_iff y.val (a.val * j) m).mp hy_eq
  have hmod_N : ((N / m) * y.val) % N = ((N / m) * (a.val * j)) % N := by
    have hN_mul : (N / m) * m = N := Nat.div_mul_cancel hdiv
    conv_lhs => arg 2; rw [← hN_mul]
    conv_rhs => arg 2; rw [← hN_mul]
    rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hmod_m]
  have hcast_eq : (((N / m) * y.val : ℕ) : ZMod N) = (((N / m) * (a.val * j) : ℕ) : ZMod N) :=
    (ZMod.natCast_eq_natCast_iff _ _ N).mpr hmod_N
  let q : ℕ := N / m
  have ha_mul : a * ((q * j : ℕ) : ZMod N) = ((q * (a.val * j) : ℕ) : ZMod N) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    rw [← Nat.cast_mul]
    congr 1
    ring
  exact ha_mul.trans hcast_eq.symm

/-- If $m \mid N$ ($N \ne 0$) and reduction modulo $m$ maps $A \subseteq \mathbb{Z}/N\mathbb{Z}$
(with $|A| = m$) bijectively onto $\mathbb{Z}/m\mathbb{Z}$, then
`(A, standardCyclicSpectrum N m)` is a cyclic spectral pair in $\mathbb{Z}/N\mathbb{Z}$. -/
theorem isCyclicSpectralPair_standardCyclicSpectrum_of_bijOn_castHom {N m : ℕ} [NeZero N]
    {A : Finset (ZMod N)} (hm : A.card = m) (hdiv : m ∣ N)
    (hbij : Set.BijOn (ZMod.castHom hdiv (ZMod m)) (A : Set (ZMod N)) Set.univ) :
    IsCyclicSpectralPair A (standardCyclicSpectrum N m) := by
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hdiv (NeZero.pos N)
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hq_pos : 0 < N / m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hdiv) hm_pos
  have hA_ne : A.Nonempty := Finset.card_pos.mp (hm ▸ hm_pos)
  have hcard_spec : (standardCyclicSpectrum N m).card = m := card_standardCyclicSpectrum hdiv
  rw [isCyclicSpectralPair_iff_conjTranspose_mul]
  refine ⟨hA_ne, by rw [hm, hcard_spec], Matrix.ext fun l₁ l₂ ↦ ?_⟩
  rw [conjTranspose_mul_cyclicCharMatrix_apply, hcard_spec, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  obtain ⟨j₁, hj₁, hjl₁⟩ := mem_standardCyclicSpectrum_iff.mp l₁.2
  obtain ⟨j₂, hj₂, hjl₂⟩ := mem_standardCyclicSpectrum_iff.mp l₂.2
  let k : ZMod m := (j₂ : ZMod m) - (j₁ : ZMod m)
  have hterm : ∀ a : A,
      ZMod.stdAddChar (a.1 * (l₂.1 - l₁.1)) =
        ZMod.stdAddChar (ZMod.castHom hdiv (ZMod m) a.1 * k) := fun a ↦ by
    rw [← star_stdAddChar_mul_stdAddChar a.1 l₁.1 l₂.1, ← hjl₁, ← hjl₂,
      stdAddChar_mul_div_mul hdiv a.1 j₁, stdAddChar_mul_div_mul hdiv a.1 j₂,
      star_stdAddChar_mul_stdAddChar (ZMod.castHom hdiv (ZMod m) a.1) (j₁ : ZMod m) (j₂ : ZMod m)]
  simp_rw [hterm]
  let e : A ≃ ZMod m :=
    Equiv.ofBijective (fun a : A ↦ ZMod.castHom hdiv (ZMod m) a.1)
      ⟨fun a₁ a₂ h ↦ Subtype.ext (hbij.injOn a₁.2 a₂.2 h),
        fun u ↦ by
          obtain ⟨a, ha, rfl⟩ := hbij.surjOn (Set.mem_univ u)
          exact ⟨⟨a, ha⟩, rfl⟩⟩
  have hsum : (∑ a : A, ZMod.stdAddChar (ZMod.castHom hdiv (ZMod m) a.1 * k)) =
      ∑ u : ZMod m, ZMod.stdAddChar (u * k) :=
    Fintype.sum_equiv e _ (fun u ↦ ZMod.stdAddChar (u * k)) fun _ ↦ rfl
  rw [hsum]
  have hk_eq : l₁ = l₂ ↔ k = 0 := by
    refine ⟨fun heq ↦ ?_, fun hk0 ↦ ?_⟩
    · have hl_eq : l₁.1 = l₂.1 := congrArg Subtype.val heq
      have hcast_eq : (((N / m) * j₁ : ℕ) : ZMod N) = (((N / m) * j₂ : ℕ) : ZMod N) :=
        hjl₁.trans (hl_eq.trans hjl₂.symm)
      have hlt₁ : (N / m) * j₁ < N := by
        calc (N / m) * j₁ < (N / m) * m := Nat.mul_lt_mul_of_pos_left hj₁ hq_pos
          _ = N := Nat.div_mul_cancel hdiv
      have hlt₂ : (N / m) * j₂ < N := by
        calc (N / m) * j₂ < (N / m) * m := Nat.mul_lt_mul_of_pos_left hj₂ hq_pos
          _ = N := Nat.div_mul_cancel hdiv
      have hval := congrArg ZMod.val hcast_eq
      rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
      have hj_eq : j₁ = j₂ := Nat.eq_of_mul_eq_mul_left hq_pos hval
      simp [k, hj_eq]
    · have hcast_m : (j₁ : ZMod m) = (j₂ : ZMod m) := (sub_eq_zero.mp hk0).symm
      have hval := congrArg ZMod.val hcast_m
      rw [ZMod.val_natCast_of_lt hj₁, ZMod.val_natCast_of_lt hj₂] at hval
      exact Subtype.ext (hjl₁.symm.trans (hval ▸ hjl₂))
  split_ifs with heq
  · have hk0 : k = 0 := hk_eq.mp heq
    simp [hk0, ZMod.card]
  · have hkne : k ≠ 0 := mt hk_eq.mpr heq
    have hshift : (∑ u : ZMod m, ZMod.stdAddChar (u * k)) =
        ∑ u : ZMod m, (ZMod.stdAddChar (N := m)).mulShift k u := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [AddChar.mulShift_apply, mul_comm]
    rw [hshift]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m hkne)

/-- If $m \mid N$ ($N \ne 0$) and reduction modulo $m$ maps $A \subseteq \mathbb{Z}/N\mathbb{Z}$
(with $|A| = m$) bijectively onto $\mathbb{Z}/m\mathbb{Z}$, then $A$ is cyclic spectral in
$\mathbb{Z}/N\mathbb{Z}$. -/
theorem isCyclicSpectral_of_bijOn_castHom {N m : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hm : A.card = m) (hdiv : m ∣ N)
    (hbij : Set.BijOn (ZMod.castHom hdiv (ZMod m)) (A : Set (ZMod N)) Set.univ) :
    IsCyclicSpectral A :=
  ⟨standardCyclicSpectrum N m,
    isCyclicSpectralPair_standardCyclicSpectrum_of_bijOn_castHom hm hdiv hbij⟩

/-- Equivalence between tiling $\mathbb{Z}/N\mathbb{Z}$ and being a complete residue transversal
modulo $m = |A|$ for square-free $N \ge 1$. -/
theorem tilesCyclic_iff_exists_dvd_bijOn_castHom {N m : ℕ} [NeZero N] (hsq : Squarefree N)
    {A : Finset (ZMod N)} (hm : A.card = m) :
    TilesCyclic A ↔
      ∃ hdiv : m ∣ N, Set.BijOn (ZMod.castHom hdiv (ZMod m)) (A : Set (ZMod N)) Set.univ :=
  ⟨dvd_and_bijOn_castHom_of_tilesCyclic hsq hm,
    fun ⟨hdiv, hbij⟩ ↦ tilesCyclic_of_bijOn_castHom hm hdiv hbij⟩

end TransversalToTilingAndSpectrum

/-! ### 5. Non-degenerate benchmark witness on $\mathbb{Z}/30\mathbb{Z}$ -/

section BenchmarkWitness

/-- Non-degenerate intended-domain witness in $\mathbb{Z}/30\mathbb{Z}$ ($30 = 2 \cdot 3 \cdot 5$
square-free): the non-subgroup complete residue transversal $A = \{0, 4, 7, 11, 14, 21\}$ modulo $6$
tiles $\mathbb{Z}/30\mathbb{Z}$ with complement `subgroupMultiples 30 6`, admits the canonical
spectrum `standardCyclicSpectrum 30 6`, and remains a tiling complement under coprime prime dilation
by $r = 5$ ($5 \nmid 6$). -/
theorem exists_nondegenerate_transversal_tiling_spectrum_zmod_thirty :
    ∃ A : Finset (ZMod 30),
      Squarefree 30 ∧
      A.card = 6 ∧
      ¬ (∀ x ∈ A, ∀ y ∈ A, x + y ∈ A) ∧
      ZMod.IsTiling A (subgroupMultiples 30 6) ∧
      IsCyclicSpectralPair A (standardCyclicSpectrum 30 6) ∧
      ZMod.IsTiling (A.image (fun c : ZMod 30 ↦ (5 : ZMod 30) * c))
        (subgroupMultiples 30 6) := by
  let A : Finset (ZMod 30) := {0, 4, 7, 11, 14, 21}
  have hsq : Squarefree 30 := by
    intro x hx
    by_contra hx_not_unit
    have hx_ne1 : x ≠ 1 := fun h1 ↦ hx_not_unit (h1 ▸ isUnit_one)
    have hle : x * x ≤ 30 := Nat.le_of_dvd (by decide) hx
    have hlt : x < 6 := by
      by_contra hge
      have h36 : 36 ≤ x * x := Nat.mul_le_mul (not_lt.mp hge) (not_lt.mp hge)
      omega
    have hdec : ∀ q ∈ Finset.range 6, q ≠ 1 → ¬ q * q ∣ 30 := by decide
    exact hdec x (Finset.mem_range.mpr hlt) hx_ne1 hx
  have hm : A.card = 6 := by decide
  have hnot_sub : ¬ (∀ x ∈ A, ∀ y ∈ A, x + y ∈ A) := by decide
  have hdiv : 6 ∣ 30 := ⟨5, rfl⟩
  have hbij : Set.BijOn (ZMod.castHom hdiv (ZMod 6)) (A : Set (ZMod 30)) Set.univ := by
    refine bijOn_castHom_of_injOn_of_card_eq hm hdiv ?_
    intro x hx y hy hxy
    rw [← ZMod.natCast_val_eq_castHom hdiv, ← ZMod.natCast_val_eq_castHom hdiv] at hxy
    have hdec : ∀ x ∈ A, ∀ y ∈ A, (x.val : ZMod 6) = (y.val : ZMod 6) → x = y := by decide
    exact hdec x hx y hy hxy
  have htil : ZMod.IsTiling A (subgroupMultiples 30 6) :=
    isTiling_subgroupMultiples_of_bijOn_castHom hm hdiv hbij
  have hspec : IsCyclicSpectralPair A (standardCyclicSpectrum 30 6) :=
    isCyclicSpectralPair_standardCyclicSpectrum_of_bijOn_castHom hm hdiv hbij
  have hdil : ZMod.IsTiling (A.image (fun c : ZMod 30 ↦ (5 : ZMod 30) * c))
      (subgroupMultiples 30 6) :=
    (finite_dilation htil hm (by decide : Nat.Prime 5) (by decide : ¬ 5 ∣ 6)).2
  exact ⟨A, hsq, hm, hnot_sub, htil, hspec, hdil⟩

end BenchmarkWitness

end Papers.arxiv_2610_02218
