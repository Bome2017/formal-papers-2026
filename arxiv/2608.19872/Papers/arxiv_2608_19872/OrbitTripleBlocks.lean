module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Márk Marosi, "New upper and lower bounds on
   covering codes K_q(n,R) for alphabets of size 5 <= q <= 21", arXiv:2608.19872 (v3),
   https://arxiv.org/abs/2608.19872. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19872.SdpCertificate
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic
public import Mathlib.Algebra.Group.Action.Prod

import PaperLib.Optimization.Conic.SemidefiniteCone

/-!
# Wreath-Product Hamming Automorphisms, Triple Orbits, and Cubic Moment Blocks

Formalizes the canonical permutation wreath-product automorphism group `HammingAut q n :=
TauCeti.WreathProduct (Equiv.Perm (Fin q)) (Fin n)` ($S_q \wr S_n$) of the Hamming graph $H(n, q)$,
its diagonal `MulAction` on ordered word triples `HammingTriple q n`, the canonical orbit quotient
`TripleOrbit q n := MulAction.orbitRel.Quotient (HammingAut q n) (HammingTriple q n)`, the
symmetrized code-triple moment vector `orbitCodePoint q n C`, the orbit-localized sphere-covering
kernels over `TauCeti.hammingBall`, and the unreduced $(1 + q^n) \times (1 + q^n)$ cubic moment and
localizing semidefinite blocks $M_1(r), M_0(r)$ used in the $S_q \wr S_n$-orbit cubic covering-code
SDP relaxation (`\label{sec:lb}`, `\label{app:sdp}`) of Márk Marosi, *New upper and lower bounds on
covering codes $K_q(n,R)$ for alphabets of size $5 \le q \le 21$* (`arXiv:2608.19872v3`), verified
under standard Lean axioms.

## Main declarations
- `HammingWord`, `HammingTriple`, `HammingAut`, `hammingDist_smul`, `mem_hammingBall_smul`:
  canonical `TauCeti.WreathProduct (Equiv.Perm (Fin q)) (Fin n)` action preserving `hammingDist`.
- `TripleOrbit`, `tripleOrbitEquiv`, `orbitOf`, `orbitOf_smul`, `orbitCard`, `orbitCodePoint`:
  canonical `MulAction.orbitRel.Quotient` word-triple orbits and symmetrized moment vector $x_C$.
- `orbitBlockM1Coeff`, `orbitBlockM0Const`, `orbitBlockM0Coeff`, `orbitBlockM1_posSemidef`,
  `orbitBlockM0_posSemidef`: symmetric $(1 + q^n) \times (1 + q^n)$ cubic moment and localizing
  block matrices and their positive-semidefiniteness at `orbitCodePoint q n C`.
- `ballTripleCount`, `pairOrbitFiberCount`, `sum_orbitLinCoeff_mul_orbitCodePoint`: orbit-localized
  sphere-covering kernels and triple-moment evaluation identities.

## Source correspondence
- `main.tex` (`\label{sec:lb}`, `\label{app:sdp}`).
-/

public section

namespace Papers.arxiv_2608_19872

open Finset Function Matrix Set TauCeti

/-! ### Wreath-product Hamming automorphisms and canonical word-triple orbits -/

section TripleOrbits

/-- Word space `Fin n → Fin q` for the Hamming graph `H(n, q)`. -/
abbrev HammingWord (q n : ℕ) : Type := Fin n → Fin q

/-- Triple of words `(u, v, w)` in `H(n, q)³`. -/
abbrev HammingTriple (q n : ℕ) : Type :=
  HammingWord q n × HammingWord q n × HammingWord q n

/-- Canonical permutation wreath-product automorphism group `S_q ≀ S_n` of `H(n, q)`. -/
abbrev HammingAut (q n : ℕ) : Type :=
  TauCeti.WreathProduct (Equiv.Perm (Fin q)) (Fin n)

/-- File-local `Fintype` instance on `HammingAut q n`. -/
local instance instFintypeHammingAut (q n : ℕ) : Fintype (HammingAut q n) :=
  Fintype.ofEquiv ((Fin n → Equiv.Perm (Fin q)) × Equiv.Perm (Fin n))
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun g ↦ (g.left, g.right)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Every `g : HammingAut q n` preserves Hamming distance on `Fin n → Fin q`. -/
theorem hammingDist_smul {q n : ℕ} (g : HammingAut q n) (x y : HammingWord q n) :
    hammingDist (g • x) (g • y) = hammingDist x y := by
  simp only [hammingDist, TauCeti.WreathProduct.product_smul, Equiv.Perm.smul_def,
    (g.left _).injective.ne_iff]
  exact Finset.card_bij (fun i _ ↦ g.right⁻¹ i)
    (fun i hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ g.right⁻¹.injective h)
    (fun j hj ↦ ⟨g.right j, by simpa using hj, by simp⟩)

/-- Membership in `TauCeti.hammingBall` is invariant under `HammingAut q n`. -/
theorem mem_hammingBall_smul {q n : ℕ} (g : HammingAut q n)
    (x y : HammingWord q n) (R : ℕ) :
    g • x ∈ TauCeti.hammingBall (g • y) R ↔ x ∈ TauCeti.hammingBall y R := by
  simp only [TauCeti.mem_hammingBall, hammingDist_smul]

/-- Canonical orbit quotient of `HammingTriple q n` under `HammingAut q n` ($S_q \wr S_n$). -/
abbrev TripleOrbit (q n : ℕ) : Type :=
  MulAction.orbitRel.Quotient (HammingAut q n) (HammingTriple q n)

/-- `Fintype` instance on `TripleOrbit q n`. -/
noncomputable scoped instance instFintypeTripleOrbit (q n : ℕ) : Fintype (TripleOrbit q n) :=
  @Quotient.fintype _ _ (MulAction.orbitRel (HammingAut q n) (HammingTriple q n))
    (Classical.decRel _)

/-- Equivalence indexing all `HammingAut q n`-orbits of word triples. -/
noncomputable def tripleOrbitEquiv (q n : ℕ) :
    Fin (Fintype.card (TripleOrbit q n)) ≃ TripleOrbit q n :=
  (Fintype.equivFin (TripleOrbit q n)).symm

/-- Orbit index `Fin (Fintype.card (TripleOrbit q n))` of a word triple `t`. -/
noncomputable def orbitOf (q n : ℕ) (t : HammingTriple q n) :
    Fin (Fintype.card (TripleOrbit q n)) :=
  (tripleOrbitEquiv q n).symm
    (Quotient.mk (MulAction.orbitRel (HammingAut q n) (HammingTriple q n)) t)

/-- `orbitOf` is invariant under the diagonal `HammingAut q n` action. -/
theorem orbitOf_smul {q n : ℕ} (g : HammingAut q n) (t : HammingTriple q n) :
    orbitOf q n (g • t) = orbitOf q n t := by
  unfold orbitOf
  congr 1
  exact Quotient.sound ⟨g, rfl⟩

/-- Number of word triples in `HammingAut q n`-orbit `v`. -/
noncomputable def orbitCard (q n : ℕ) (v : Fin (Fintype.card (TripleOrbit q n))) : ℕ :=
  (Finset.univ.filter fun t : HammingTriple q n ↦ orbitOf q n t = v).card

/-- Definitional expansion of `orbitCard`. -/
theorem orbitCard_def (q n : ℕ) (v : Fin (Fintype.card (TripleOrbit q n))) :
    orbitCard q n v = (Finset.univ.filter fun t : HammingTriple q n ↦ orbitOf q n t = v).card := by
  rfl

/-- Every `HammingAut q n`-orbit of word triples has positive cardinality. -/
theorem orbitCard_pos (q n : ℕ) (v : Fin (Fintype.card (TripleOrbit q n))) :
    0 < orbitCard q n v := by
  rw [orbitCard, Finset.card_pos]
  obtain ⟨t, ht⟩ := Quotient.exists_rep (tripleOrbitEquiv q n v)
  exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, by simp [orbitOf, ht]⟩⟩

/-- Symmetrized triple-orbit point `x_C(v)` averaging `1_{u ∈ C} 1_{v ∈ C} 1_{w ∈ C}` over
all triples `(u, v, w)` in orbit `v`. -/
noncomputable def orbitCodePoint (q n : ℕ) (C : Set (Fin n → Fin q))
    (v : Fin (Fintype.card (TripleOrbit q n))) : ℝ := by
  classical
  exact ((Finset.univ.filter fun t : HammingTriple q n ↦
    orbitOf q n t = v ∧ t.1 ∈ C ∧ t.2.1 ∈ C ∧ t.2.2 ∈ C).card : ℝ) / (orbitCard q n v : ℝ)

/-- Every coordinate of `orbitCodePoint q n C` is nonnegative. -/
theorem orbitCodePoint_nonneg (q n : ℕ) (C : Set (Fin n → Fin q))
    (v : Fin (Fintype.card (TripleOrbit q n))) :
    0 ≤ orbitCodePoint q n C v := by
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Sum of an orbit-invariant triple weight `f` over all word triples in orbit `v`. -/
noncomputable def orbitLinCoeff (q n : ℕ) (f : HammingTriple q n → ℝ)
    (v : Fin (Fintype.card (TripleOrbit q n))) : ℝ :=
  ∑ t ∈ Finset.univ.filter (fun t : HammingTriple q n ↦ orbitOf q n t = v), f t

/-- Definitional expansion of `orbitLinCoeff`. -/
theorem orbitLinCoeff_apply (q n : ℕ) (f : HammingTriple q n → ℝ)
    (v : Fin (Fintype.card (TripleOrbit q n))) :
    orbitLinCoeff q n f v =
      ∑ t ∈ Finset.univ.filter (fun t : HammingTriple q n ↦ orbitOf q n t = v), f t := by
  rfl

/-- Constant-`1` `orbitLinCoeff` equals `(orbitCard q n v : ℝ)`. -/
theorem orbitLinCoeff_one (q n : ℕ) (v : Fin (Fintype.card (TripleOrbit q n))) :
    orbitLinCoeff q n (fun _ ↦ 1) v = (orbitCard q n v : ℝ) := by
  simp [orbitLinCoeff, orbitCard]

private def swapWordsAut {q n : ℕ} (w₁ w₂ : HammingWord q n) : HammingAut q n :=
  SemidirectProduct.inl fun k ↦ Equiv.swap (w₁ k) (w₂ k)

private theorem smul_swapWordsAut_left {q n : ℕ} (w₁ w₂ : HammingWord q n) :
    swapWordsAut w₁ w₂ • w₁ = w₂ := by
  rw [swapWordsAut, TauCeti.WreathProduct.product_inl_smul]
  funext k
  exact Equiv.swap_apply_left (w₁ k) (w₂ k)

private theorem smul_swapWordsAut_right {q n : ℕ} (w₁ w₂ : HammingWord q n) :
    swapWordsAut w₁ w₂ • w₂ = w₁ := by
  rw [swapWordsAut, TauCeti.WreathProduct.product_inl_smul]
  funext k
  exact Equiv.swap_apply_right (w₁ k) (w₂ k)

private theorem orbitOf_diag_symm {q n : ℕ} (w₁ w₂ : HammingWord q n) :
    orbitOf q n (w₁, w₁, w₂) = orbitOf q n (w₂, w₂, w₁) := by
  have hact : swapWordsAut w₁ w₂ • ((w₁, w₁, w₂) : HammingTriple q n) = (w₂, w₂, w₁) := by
    change (swapWordsAut w₁ w₂ • w₁, swapWordsAut w₁ w₂ • w₁, swapWordsAut w₁ w₂ • w₂) =
      (w₂, w₂, w₁)
    rw [smul_swapWordsAut_left, smul_swapWordsAut_right]
  rw [← hact, orbitOf_smul]

/-! ### Augmented $(1 + q^n) \times (1 + q^n)$ cubic moment and localizing PSD blocks -/

/-- Augmented word index mapping `0 ↦ r` and `1 + idx ↦ wordIndexEquiv q n idx`. -/
noncomputable def augWord (q n : ℕ) (r : HammingWord q n) (k : Fin (1 + q ^ n)) :
    HammingWord q n :=
  if hk : k.1 = 0 then r else wordIndexEquiv q n ⟨k.1 - 1, by omega⟩

/-- Orbit coefficient matrix $A_{M_1(r), v}$ for the positive cubic moment block $M_1(r)$
anchored at word $r \in H(n, q)$. -/
noncomputable def orbitBlockM1Coeff (q n : ℕ) (r : HammingWord q n)
    (v : Fin (Fintype.card (TripleOrbit q n))) :
    Matrix (Fin (1 + q ^ n)) (Fin (1 + q ^ n)) ℝ :=
  Matrix.of fun i j ↦
    (if orbitOf q n (r, augWord q n r i, augWord q n r j) = v then (1 / 2 : ℝ) else 0) +
      (if orbitOf q n (r, augWord q n r j, augWord q n r i) = v then (1 / 2 : ℝ) else 0)

/-- Nonzero constant matrix $C_{M_0(r)} = E_{0,0}$ for the localizing block $M_0(r)$. -/
noncomputable def orbitBlockM0Const (q n : ℕ) :
    Matrix (Fin (1 + q ^ n)) (Fin (1 + q ^ n)) ℝ :=
  Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then 1 else 0

/-- Pair-moment matrix coefficient $A^{\mathrm{pair}}_{M_0(r), v}$ for block $M_0(r)$. -/
noncomputable def orbitBlockM0PairCoeff (q n : ℕ) (r : HammingWord q n)
    (v : Fin (Fintype.card (TripleOrbit q n))) :
    Matrix (Fin (1 + q ^ n)) (Fin (1 + q ^ n)) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then 0
    else
      let a := if i.1 = 0 then augWord q n r j else augWord q n r i
      let b := if j.1 = 0 then augWord q n r i else augWord q n r j
      if orbitOf q n (a, a, b) = v then 1 else 0

/-- Orbit coefficient matrix $A_{M_0(r), v}$ for the complementary localizing block $M_0(r)$. -/
noncomputable def orbitBlockM0Coeff (q n : ℕ) (r : HammingWord q n)
    (v : Fin (Fintype.card (TripleOrbit q n))) :
    Matrix (Fin (1 + q ^ n)) (Fin (1 + q ^ n)) ℝ :=
  orbitBlockM0PairCoeff q n r v - orbitBlockM1Coeff q n r v

/-- Symmetry of `orbitBlockM1Coeff`. -/
theorem orbitBlockM1Coeff_isSymm (q n : ℕ) (r : HammingWord q n)
    (v : Fin (Fintype.card (TripleOrbit q n))) :
    (orbitBlockM1Coeff q n r v).IsSymm := by
  ext i j; simp [orbitBlockM1Coeff, add_comm]

/-- Symmetry of `orbitBlockM0Const`. -/
theorem orbitBlockM0Const_isSymm (q n : ℕ) :
    (orbitBlockM0Const q n).IsSymm := by
  ext i j; simp [orbitBlockM0Const, and_comm]

private theorem orbitBlockM0PairCoeff_isSymm (q n : ℕ) (r : HammingWord q n)
    (v : Fin (Fintype.card (TripleOrbit q n))) :
    (orbitBlockM0PairCoeff q n r v).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, orbitBlockM0PairCoeff, Matrix.of_apply]
  by_cases h0 : j.1 = 0 ∧ i.1 = 0
  · simp [h0]
  · have h0' : ¬ (i.1 = 0 ∧ j.1 = 0) := fun h ↦ h0 ⟨h.2, h.1⟩
    simp only [h0, h0', ↓reduceIte]
    rw [orbitOf_diag_symm (if j.1 = 0 then augWord q n r i else augWord q n r j)
      (if i.1 = 0 then augWord q n r j else augWord q n r i)]

/-- Symmetry of `orbitBlockM0Coeff`. -/
theorem orbitBlockM0Coeff_isSymm (q n : ℕ) (r : HammingWord q n)
    (v : Fin (Fintype.card (TripleOrbit q n))) :
    (orbitBlockM0Coeff q n r v).IsSymm := by
  rw [orbitBlockM0Coeff, Matrix.IsSymm, Matrix.transpose_sub,
    orbitBlockM0PairCoeff_isSymm, orbitBlockM1Coeff_isSymm]

/-! ### Orbit-localized sphere-covering kernels -/

/-- Number of centers `y` with `(t.1, t.2.1, y)` in orbit `o` and `t.2.2 ∈ hammingBall y R`. -/
noncomputable def ballTripleCount (q n R : ℕ)
    (o : Fin (Fintype.card (TripleOrbit q n))) (t : HammingTriple q n) : ℝ :=
  ((Finset.univ.filter fun y : HammingWord q n ↦
    orbitOf q n (t.1, t.2.1, y) = o ∧ t.2.2 ∈ TauCeti.hammingBall y R).card : ℝ)

/-- Definitional expansion of `ballTripleCount`. -/
theorem ballTripleCount_apply (q n R : ℕ)
    (o : Fin (Fintype.card (TripleOrbit q n))) (t : HammingTriple q n) :
    ballTripleCount q n R o t =
      ((Finset.univ.filter fun y : HammingWord q n ↦
        orbitOf q n (t.1, t.2.1, y) = o ∧ t.2.2 ∈ TauCeti.hammingBall y R).card : ℝ) := by
  rfl

/-- Fiber size `|{y : orbitOf (u, v, y) = o}|` for a word pair `(u, v)` and triple orbit `o`. -/
noncomputable def pairOrbitFiberCount (q n : ℕ)
    (o : Fin (Fintype.card (TripleOrbit q n))) (u v : HammingWord q n) : ℝ :=
  ((Finset.univ.filter fun y : HammingWord q n ↦ orbitOf q n (u, v, y) = o).card : ℝ)

/-- Definitional expansion of `pairOrbitFiberCount`. -/
theorem pairOrbitFiberCount_apply (q n : ℕ)
    (o : Fin (Fintype.card (TripleOrbit q n))) (u v : HammingWord q n) :
    pairOrbitFiberCount q n o u v =
      ((Finset.univ.filter fun y : HammingWord q n ↦ orbitOf q n (u, v, y) = o).card : ℝ) := by
  rfl

/-- Automorphism invariance of `ballTripleCount`. -/
theorem ballTripleCount_smul (q n R : ℕ)
    (o : Fin (Fintype.card (TripleOrbit q n))) (g : HammingAut q n) (t : HammingTriple q n) :
    ballTripleCount q n R o (g • t) = ballTripleCount q n R o t := by
  simp only [ballTripleCount, Nat.cast_inj]
  refine Finset.card_bij (fun y _ ↦ g⁻¹ • y)
    (fun y hy ↦ ?_)
    (fun _ _ _ _ h ↦ MulAction.injective g⁻¹ h)
    (fun y' hy' ↦ ⟨g • y', ?_, inv_smul_smul g y'⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    have hact : g • ((t.1, t.2.1, g⁻¹ • y) : HammingTriple q n) =
        ((g • t).1, (g • t).2.1, y) := by
      change (g • t.1, g • t.2.1, g • (g⁻¹ • y)) = (g • t.1, g • t.2.1, y)
      rw [smul_inv_smul]
    rw [← orbitOf_smul g, hact, ← mem_hammingBall_smul g, smul_inv_smul]
    exact hy
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy' ⊢
    change orbitOf q n (g • (t.1, t.2.1, y')) = o ∧
      g • t.2.2 ∈ TauCeti.hammingBall (g • y') R
    rw [orbitOf_smul, mem_hammingBall_smul]
    exact hy'

/-- Automorphism invariance of `pairOrbitFiberCount`. -/
theorem pairOrbitFiberCount_smul (q n : ℕ)
    (o : Fin (Fintype.card (TripleOrbit q n))) (g : HammingAut q n)
    (u v : HammingWord q n) :
    pairOrbitFiberCount q n o (g • u) (g • v) =
      pairOrbitFiberCount q n o u v := by
  simp only [pairOrbitFiberCount, Nat.cast_inj]
  refine Finset.card_bij (fun y _ ↦ g⁻¹ • y)
    (fun y hy ↦ ?_)
    (fun _ _ _ _ h ↦ MulAction.injective g⁻¹ h)
    (fun y' hy' ↦ ⟨g • y', ?_, inv_smul_smul g y'⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    have hact : g • ((u, v, g⁻¹ • y) : HammingTriple q n) = (g • u, g • v, y) := by
      change (g • u, g • v, g • (g⁻¹ • y)) = (g • u, g • v, y)
      rw [smul_inv_smul]
    rw [← orbitOf_smul g, hact, hy]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy' ⊢
    change orbitOf q n (g • (u, v, y')) = o
    rw [orbitOf_smul]
    exact hy'

/-! ### Moment evaluation and group-averaged PSD block identities -/

/-- Pairing `orbitLinCoeff q n f` with `orbitCodePoint q n C` for a `HammingAut`-invariant
function `f` evaluates the exact sum of `f` over `C³`. -/
theorem sum_orbitLinCoeff_mul_orbitCodePoint (q n : ℕ) (C : Set (Fin n → Fin q))
    (f : HammingTriple q n → ℝ)
    (hf : ∀ (g : HammingAut q n) (t : HammingTriple q n), f (g • t) = f t) :
    ∑ v, orbitLinCoeff q n f v * orbitCodePoint q n C v =
      ∑ t : HammingTriple q n,
        C.indicator (fun _ ↦ (1 : ℝ)) t.1 *
          C.indicator (fun _ ↦ (1 : ℝ)) t.2.1 *
          C.indicator (fun _ ↦ (1 : ℝ)) t.2.2 * f t := by
  classical
  have hterm : ∀ v : Fin (Fintype.card (TripleOrbit q n)),
      orbitLinCoeff q n f v * orbitCodePoint q n C v =
        ∑ t ∈ Finset.univ.filter (fun t : HammingTriple q n ↦ orbitOf q n t = v),
          if t.1 ∈ C ∧ t.2.1 ∈ C ∧ t.2.2 ∈ C then f t else 0 := by
    intro v
    obtain ⟨t₀, ht₀⟩ := Quotient.exists_rep (tripleOrbitEquiv q n v)
    have hv₀ : orbitOf q n t₀ = v := by simp [orbitOf, ht₀]
    have hconst : ∀ t ∈ Finset.univ.filter (fun t : HammingTriple q n ↦ orbitOf q n t = v),
        f t = f t₀ := by
      intro t ht
      have htv : orbitOf q n t = orbitOf q n t₀ :=
        ((Finset.mem_filter.mp ht).2).trans hv₀.symm
      have hq :
          (Quotient.mk (MulAction.orbitRel (HammingAut q n) (HammingTriple q n)) t :
            TripleOrbit q n) =
            Quotient.mk (MulAction.orbitRel (HammingAut q n) (HammingTriple q n)) t₀ :=
        (tripleOrbitEquiv q n).symm.injective htv
      obtain ⟨g, hg⟩ := Quotient.exact hq
      rw [← hg, hf]
    have hlin : orbitLinCoeff q n f v = (orbitCard q n v : ℝ) * f t₀ := by
      rw [orbitLinCoeff, Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, orbitCard]
    have hpos : (orbitCard q n v : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (orbitCard_pos q n v)).ne'
    have hfilt : (Finset.univ.filter fun t : HammingTriple q n ↦
        orbitOf q n t = v ∧ t.1 ∈ C ∧ t.2.1 ∈ C ∧ t.2.2 ∈ C) =
        (Finset.univ.filter fun t : HammingTriple q n ↦ orbitOf q n t = v).filter
          (fun t : HammingTriple q n ↦ t.1 ∈ C ∧ t.2.1 ∈ C ∧ t.2.2 ∈ C) := by
      ext t; simp
    rw [hlin, orbitCodePoint, hfilt, mul_assoc, mul_comm (f t₀), ← mul_assoc,
      mul_div_cancel₀ _ hpos, ← Finset.sum_filter,
      Finset.sum_congr rfl (fun t ht ↦ hconst t (Finset.mem_filter.mp ht).1),
      Finset.sum_const, nsmul_eq_mul]
  simp_rw [hterm]
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [Set.indicator_apply]
  split_ifs <;> simp_all

/-- Sum of `C.indicator 1` over `HammingWord q n` equals `Nat.card C`. -/
theorem sum_code_indicator_eq_natCard (q n : ℕ) (C : Set (Fin n → Fin q)) :
    ∑ u : HammingWord q n, C.indicator (fun _ ↦ (1 : ℝ)) u = (Nat.card C : ℝ) := by
  classical
  simp_rw [Set.indicator_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfilter : Finset.univ.filter (fun u : HammingWord q n ↦ u ∈ C) = C.toFinset := by
    ext u; simp
  rw [hfilter, Set.toFinset_card, Nat.card_eq_fintype_card]

/-- Diagonal collapse of a triple-indicator sum along `t.1 = t.2.1 = t.2.2`. -/
theorem sum_triple_deg1 (q n : ℕ) (C : Set (Fin n → Fin q))
    (F₁ : HammingWord q n → ℝ) :
    (∑ t : HammingTriple q n,
        C.indicator (fun _ ↦ (1 : ℝ)) t.1 *
          C.indicator (fun _ ↦ (1 : ℝ)) t.2.1 *
          C.indicator (fun _ ↦ (1 : ℝ)) t.2.2 *
          (if t.1 = t.2.1 ∧ t.2.1 = t.2.2 then F₁ t.1 else 0)) =
      ∑ u : HammingWord q n, C.indicator (fun _ ↦ (1 : ℝ)) u * F₁ u := by
  classical
  have hprod : ∀ t : HammingTriple q n,
      C.indicator (fun _ ↦ (1 : ℝ)) t.1 *
        C.indicator (fun _ ↦ (1 : ℝ)) t.2.1 *
        C.indicator (fun _ ↦ (1 : ℝ)) t.2.2 *
        (if t.1 = t.2.1 ∧ t.2.1 = t.2.2 then F₁ t.1 else 0) =
        if t.2.1 = t.2.2 then
          (if t.1 = t.2.1 then C.indicator (fun _ ↦ (1 : ℝ)) t.1 * F₁ t.1 else 0)
        else 0 := by
    intro t; simp only [Set.indicator_apply]; split_ifs <;> simp_all
  simp_rw [hprod]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_ite_eq]

/-- Pair collapse of a triple-indicator sum along `t.2.1 = t.2.2`. -/
theorem sum_triple_deg2_right (q n : ℕ) (C : Set (Fin n → Fin q))
    (F₂ : HammingWord q n → HammingWord q n → ℝ) :
    (∑ t : HammingTriple q n,
        C.indicator (fun _ ↦ (1 : ℝ)) t.1 *
          C.indicator (fun _ ↦ (1 : ℝ)) t.2.1 *
          C.indicator (fun _ ↦ (1 : ℝ)) t.2.2 *
          (if t.2.1 = t.2.2 then F₂ t.1 t.2.1 else 0)) =
      ∑ u : HammingWord q n, ∑ v : HammingWord q n,
        C.indicator (fun _ ↦ (1 : ℝ)) u * C.indicator (fun _ ↦ (1 : ℝ)) v * F₂ u v := by
  classical
  have hprod : ∀ t : HammingTriple q n,
      C.indicator (fun _ ↦ (1 : ℝ)) t.1 *
        C.indicator (fun _ ↦ (1 : ℝ)) t.2.1 *
        C.indicator (fun _ ↦ (1 : ℝ)) t.2.2 *
        (if t.2.1 = t.2.2 then F₂ t.1 t.2.1 else 0) =
        if t.2.1 = t.2.2 then
          C.indicator (fun _ ↦ (1 : ℝ)) t.1 * C.indicator (fun _ ↦ (1 : ℝ)) t.2.1 * F₂ t.1 t.2.1
        else 0 := by
    intro t; simp only [Set.indicator_apply]; split_ifs <;> simp_all
  simp_rw [hprod]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_ite_eq]

/-- Total triple-indicator sum over `H(n, q)³` equals `Nat.card C ^ 3`. -/
theorem sum_triple_cube_eq_natCard (q n : ℕ) (C : Set (Fin n → Fin q)) :
    (∑ t : HammingTriple q n,
        C.indicator (fun _ ↦ (1 : ℝ)) t.1 *
          C.indicator (fun _ ↦ (1 : ℝ)) t.2.1 *
          C.indicator (fun _ ↦ (1 : ℝ)) t.2.2 * 1) =
      (Nat.card C : ℝ) ^ 3 := by
  simp_rw [mul_one]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul,
    sum_code_indicator_eq_natCard]
  ring

/-- Pair-diagonal triple-indicator sum along `t.1 = t.2.1` equals `Nat.card C ^ 2`. -/
theorem sum_triple_sq_eq_natCard (q n : ℕ) (C : Set (Fin n → Fin q)) :
    (∑ t : HammingTriple q n,
        C.indicator (fun _ ↦ (1 : ℝ)) t.1 *
          C.indicator (fun _ ↦ (1 : ℝ)) t.2.1 *
          C.indicator (fun _ ↦ (1 : ℝ)) t.2.2 *
          (if t.1 = t.2.1 then (1 : ℝ) else 0)) =
      (Nat.card C : ℝ) ^ 2 := by
  classical
  calc (∑ t : HammingTriple q n,
          C.indicator (fun _ ↦ (1 : ℝ)) t.1 *
            C.indicator (fun _ ↦ (1 : ℝ)) t.2.1 *
            C.indicator (fun _ ↦ (1 : ℝ)) t.2.2 *
            (if t.1 = t.2.1 then (1 : ℝ) else 0))
      = ∑ u : HammingWord q n, ∑ v : HammingWord q n, ∑ w : HammingWord q n,
          (if u = v then C.indicator (fun _ ↦ (1 : ℝ)) u else 0) *
            C.indicator (fun _ ↦ (1 : ℝ)) w := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
          dsimp only [Set.indicator]
          split_ifs <;> simp_all
    _ = ∑ u : HammingWord q n, ∑ v : HammingWord q n,
          (if u = v then C.indicator (fun _ ↦ (1 : ℝ)) u else 0) * (Nat.card C : ℝ) := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          rw [← Finset.mul_sum, sum_code_indicator_eq_natCard]
    _ = ∑ u : HammingWord q n, C.indicator (fun _ ↦ (1 : ℝ)) u * (Nat.card C : ℝ) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← Finset.sum_mul, Fintype.sum_ite_eq]
    _ = (Nat.card C : ℝ) ^ 2 := by
          rw [← Finset.sum_mul, sum_code_indicator_eq_natCard, sq]

/-- Full-diagonal triple-indicator sum along `t.1 = t.2.1 = t.2.2` equals `Nat.card C`. -/
theorem sum_triple_diag_eq_natCard (q n : ℕ) (C : Set (Fin n → Fin q)) :
    (∑ t : HammingTriple q n,
        C.indicator (fun _ ↦ (1 : ℝ)) t.1 *
          C.indicator (fun _ ↦ (1 : ℝ)) t.2.1 *
          C.indicator (fun _ ↦ (1 : ℝ)) t.2.2 *
          (if t.1 = t.2.1 ∧ t.2.1 = t.2.2 then (1 : ℝ) else 0)) =
      (Nat.card C : ℝ) := by
  rw [sum_triple_deg1 q n C (fun _ ↦ 1)]
  simp_rw [mul_one]
  exact sum_code_indicator_eq_natCard q n C

private theorem orbitCodePoint_eq_aut_avg (q n : ℕ) (C : Set (Fin n → Fin q))
    (t₀ : HammingTriple q n) :
    orbitCodePoint q n C (orbitOf q n t₀) =
      (Fintype.card (HammingAut q n) : ℝ)⁻¹ *
        ∑ g : HammingAut q n,
          C.indicator (fun _ ↦ (1 : ℝ)) (g • t₀).1 *
            C.indicator (fun _ ↦ (1 : ℝ)) (g • t₀).2.1 *
            C.indicator (fun _ ↦ (1 : ℝ)) (g • t₀).2.2 := by
  classical
  let P : HammingTriple q n → Prop := fun t ↦ t.1 ∈ C ∧ t.2.1 ∈ C ∧ t.2.2 ∈ C
  let O := Finset.univ.filter fun t : HammingTriple q n ↦ orbitOf q n t = orbitOf q n t₀
  have hfib_eq : ∀ t ∈ O,
      (Finset.univ.filter fun g : HammingAut q n ↦ g • t₀ = t).card =
        (Finset.univ.filter fun g : HammingAut q n ↦ g • t₀ = t₀).card := by
    intro t ht
    have hq :
        (Quotient.mk (MulAction.orbitRel (HammingAut q n) (HammingTriple q n)) t :
          TripleOrbit q n) =
          Quotient.mk (MulAction.orbitRel (HammingAut q n) (HammingTriple q n)) t₀ :=
      (tripleOrbitEquiv q n).symm.injective (Finset.mem_filter.mp ht).2
    obtain ⟨g₀, hg₀⟩ := Quotient.exact hq
    dsimp only at hg₀
    refine Finset.card_bij (fun g _ ↦ g₀⁻¹ * g)
      (fun g hg ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        rw [mul_smul, hg, ← hg₀, inv_smul_smul])
      (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun h hh ↦ ⟨g₀ * h,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
          rw [mul_smul, hh, hg₀]⟩,
        inv_mul_cancel_left g₀ h⟩)
  let stabCard := (Finset.univ.filter fun g : HammingAut q n ↦ g • t₀ = t₀).card
  have hG : Fintype.card (HammingAut q n) = orbitCard q n (orbitOf q n t₀) * stabCard := by
    have hmaps : Set.MapsTo (fun g : HammingAut q n ↦ g • t₀)
        ↑(Finset.univ : Finset (HammingAut q n)) ↑O := by
      intro g _
      simp only [O, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, orbitOf_smul]
    have hcard := Finset.card_eq_sum_card_fiberwise hmaps
    rw [Finset.card_univ] at hcard
    rw [hcard, Finset.sum_congr rfl hfib_eq, Finset.sum_const, smul_eq_mul]
    rfl
  have hGP :
      (Finset.univ.filter fun g : HammingAut q n ↦ P (g • t₀)).card =
        (O.filter P).card * stabCard := by
    have hmapsP : Set.MapsTo (fun g : HammingAut q n ↦ g • t₀)
        ↑(Finset.univ.filter fun g : HammingAut q n ↦ P (g • t₀)) ↑(O.filter P) := by
      intro g hg
      simp only [O, P, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      exact ⟨orbitOf_smul g t₀, hg⟩
    have hcardP := Finset.card_eq_sum_card_fiberwise hmapsP
    have hfibP : ∀ t ∈ O.filter P,
        ((Finset.univ.filter fun g : HammingAut q n ↦ P (g • t₀)).filter
          fun g : HammingAut q n ↦ g • t₀ = t).card = stabCard := by
      intro t ht
      have htO : t ∈ O := (Finset.mem_filter.mp ht).1
      have htP : P t := (Finset.mem_filter.mp ht).2
      have hset : ((Finset.univ.filter fun g : HammingAut q n ↦ P (g • t₀)).filter
          fun g : HammingAut q n ↦ g • t₀ = t) =
          (Finset.univ.filter fun g : HammingAut q n ↦ g • t₀ = t) := by
        ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ htP, h⟩⟩
      rw [hset]
      exact hfib_eq t htO
    rw [hcardP, Finset.sum_congr rfl hfibP, Finset.sum_const, smul_eq_mul]
  have hstab_pos : 0 < stabCard :=
    Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_smul _ _⟩⟩
  have horb_pos : 0 < orbitCard q n (orbitOf q n t₀) := orbitCard_pos q n (orbitOf q n t₀)
  have hfiltO : (Finset.univ.filter fun t : HammingTriple q n ↦
      orbitOf q n t = orbitOf q n t₀ ∧ P t) = O.filter P := by
    ext t; simp [O]
  have hif : ∀ g : HammingAut q n,
      C.indicator (fun _ ↦ (1 : ℝ)) (g • t₀).1 *
        C.indicator (fun _ ↦ (1 : ℝ)) (g • t₀).2.1 *
        C.indicator (fun _ ↦ (1 : ℝ)) (g • t₀).2.2 =
        if P (g • t₀) then (1 : ℝ) else 0 := by
    intro g; simp only [P, Set.indicator_apply]; split_ifs <;> simp_all
  have hsumG :
      (∑ g : HammingAut q n,
          C.indicator (fun _ ↦ (1 : ℝ)) (g • t₀).1 *
            C.indicator (fun _ ↦ (1 : ℝ)) (g • t₀).2.1 *
            C.indicator (fun _ ↦ (1 : ℝ)) (g • t₀).2.2) =
        ((Finset.univ.filter fun g : HammingAut q n ↦ P (g • t₀)).card : ℝ) := by
    simp_rw [hif, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [orbitCodePoint, hfiltO, hsumG, hG, hGP]
  push_cast
  field_simp [Nat.cast_ne_zero.mpr horb_pos.ne', Nat.cast_ne_zero.mpr hstab_pos.ne']

private theorem sum_M1_entry (q n : ℕ) (C : Set (Fin n → Fin q)) (r : HammingWord q n)
    (i j : Fin (1 + q ^ n)) :
    (∑ v, orbitCodePoint q n C v • orbitBlockM1Coeff q n r v) i j =
      (Fintype.card (HammingAut q n) : ℝ)⁻¹ *
        ∑ g : HammingAut q n,
          (C.indicator (fun _ ↦ (1 : ℝ)) (g • r) *
              C.indicator (fun _ ↦ (1 : ℝ)) (g • augWord q n r i)) *
            (C.indicator (fun _ ↦ (1 : ℝ)) (g • r) *
              C.indicator (fun _ ↦ (1 : ℝ)) (g • augWord q n r j)) := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, orbitBlockM1Coeff, Matrix.of_apply,
    mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  rw [orbitCodePoint_eq_aut_avg, orbitCodePoint_eq_aut_avg]
  have hswap :
      (∑ g : HammingAut q n,
          C.indicator (fun _ ↦ (1 : ℝ)) (g • (r, augWord q n r j, augWord q n r i)).1 *
            C.indicator (fun _ ↦ (1 : ℝ)) (g • (r, augWord q n r j, augWord q n r i)).2.1 *
            C.indicator (fun _ ↦ (1 : ℝ)) (g • (r, augWord q n r j, augWord q n r i)).2.2) =
        ∑ g : HammingAut q n,
          C.indicator (fun _ ↦ (1 : ℝ)) (g • (r, augWord q n r i, augWord q n r j)).1 *
            C.indicator (fun _ ↦ (1 : ℝ)) (g • (r, augWord q n r i, augWord q n r j)).2.1 *
            C.indicator (fun _ ↦ (1 : ℝ)) (g • (r, augWord q n r i, augWord q n r j)).2.2 :=
    Finset.sum_congr rfl fun g _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd]; ring
  have hsq : ∀ g : HammingAut q n,
      C.indicator (fun _ ↦ (1 : ℝ)) (g • r) *
        C.indicator (fun _ ↦ (1 : ℝ)) (g • r) =
        C.indicator (fun _ ↦ (1 : ℝ)) (g • r) := fun g ↦ by
    classical dsimp only [Set.indicator]; split_ifs <;> norm_num
  have hfact :
      (∑ g : HammingAut q n,
          C.indicator (fun _ ↦ (1 : ℝ)) (g • (r, augWord q n r i, augWord q n r j)).1 *
            C.indicator (fun _ ↦ (1 : ℝ)) (g • (r, augWord q n r i, augWord q n r j)).2.1 *
            C.indicator (fun _ ↦ (1 : ℝ)) (g • (r, augWord q n r i, augWord q n r j)).2.2) =
        ∑ g : HammingAut q n,
          (C.indicator (fun _ ↦ (1 : ℝ)) (g • r) *
              C.indicator (fun _ ↦ (1 : ℝ)) (g • augWord q n r i)) *
            (C.indicator (fun _ ↦ (1 : ℝ)) (g • r) *
              C.indicator (fun _ ↦ (1 : ℝ)) (g • augWord q n r j)) :=
    Finset.sum_congr rfl fun g _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd]
      calc C.indicator (fun _ ↦ (1 : ℝ)) (g • r) *
            C.indicator (fun _ ↦ (1 : ℝ)) (g • augWord q n r i) *
            C.indicator (fun _ ↦ (1 : ℝ)) (g • augWord q n r j)
          = (C.indicator (fun _ ↦ (1 : ℝ)) (g • r) *
              C.indicator (fun _ ↦ (1 : ℝ)) (g • r)) *
              C.indicator (fun _ ↦ (1 : ℝ)) (g • augWord q n r i) *
              C.indicator (fun _ ↦ (1 : ℝ)) (g • augWord q n r j) := by rw [hsq g]
        _ = _ := by ring
  rw [hswap, hfact]
  ring

private theorem sum_M0_entry (q n : ℕ) (C : Set (Fin n → Fin q)) (r : HammingWord q n)
    (i j : Fin (1 + q ^ n)) :
    (orbitBlockM0Const q n + ∑ v, orbitCodePoint q n C v • orbitBlockM0Coeff q n r v) i j =
      (Fintype.card (HammingAut q n) : ℝ)⁻¹ *
        ∑ g : HammingAut q n,
          ((1 - C.indicator (fun _ ↦ (1 : ℝ)) (g • r)) *
              (if i.1 = 0 then 1
                else C.indicator (fun _ ↦ (1 : ℝ)) (g • augWord q n r i))) *
            ((1 - C.indicator (fun _ ↦ (1 : ℝ)) (g • r)) *
              (if j.1 = 0 then 1
                else C.indicator (fun _ ↦ (1 : ℝ)) (g • augWord q n r j))) := by
  classical
  have hsub :
      (∑ v, orbitCodePoint q n C v • orbitBlockM0Coeff q n r v) i j =
        (∑ v, orbitCodePoint q n C v • orbitBlockM0PairCoeff q n r v) i j -
          (∑ v, orbitCodePoint q n C v • orbitBlockM1Coeff q n r v) i j := by
    simp only [orbitBlockM0Coeff, smul_sub, Finset.sum_sub_distrib, Matrix.sub_apply]
  rw [Matrix.add_apply, hsub, sum_M1_entry]
  have hbase :
      orbitBlockM0Const q n i j +
          (∑ v, orbitCodePoint q n C v • orbitBlockM0PairCoeff q n r v) i j =
        (Fintype.card (HammingAut q n) : ℝ)⁻¹ *
          ∑ g : HammingAut q n,
            (if i.1 = 0 then 1
              else C.indicator (fun _ ↦ (1 : ℝ)) (g • augWord q n r i)) *
              (if j.1 = 0 then 1
                else C.indicator (fun _ ↦ (1 : ℝ)) (g • augWord q n r j)) := by
    by_cases h0 : i.1 = 0 ∧ j.1 = 0
    · have hG_ne : (Fintype.card (HammingAut q n) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨1⟩).ne'
      simp only [orbitBlockM0Const, orbitBlockM0PairCoeff, Matrix.of_apply, h0.1, h0.2, and_self,
        ↓reduceIte, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_zero,
        Finset.sum_const_zero, add_zero, mul_one, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      exact (inv_mul_cancel₀ hG_ne).symm
    · simp only [orbitBlockM0Const, orbitBlockM0PairCoeff, Matrix.of_apply, h0, ↓reduceIte,
        zero_add, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ]
      rw [orbitCodePoint_eq_aut_avg]
      congr 1
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      by_cases hi0 : i.1 = 0
      · have hj0 : j.1 ≠ 0 := fun hj ↦ h0 ⟨hi0, hj⟩
        simp only [hi0, hj0, ↓reduceIte, Prod.smul_fst, Prod.smul_snd]
        dsimp only [Set.indicator]; split_ifs <;> norm_num
      · by_cases hj0 : j.1 = 0
        · simp only [hi0, hj0, ↓reduceIte, Prod.smul_fst, Prod.smul_snd]
          dsimp only [Set.indicator]; split_ifs <;> norm_num
        · simp only [hi0, hj0, ↓reduceIte, Prod.smul_fst, Prod.smul_snd]
          dsimp only [Set.indicator]; split_ifs <;> norm_num
  have hadd_sub : ∀ a b c : ℝ, a + (b - c) = (a + b) - c := fun _ _ _ ↦ by ring
  rw [hadd_sub, hbase, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hr0 : augWord q n r 0 = r := by simp [augWord]
  have hind_r : ∀ k : Fin (1 + q ^ n),
      C.indicator (fun _ ↦ (1 : ℝ)) (g • r) *
        (if k.1 = 0 then 1 else C.indicator (fun _ ↦ (1 : ℝ)) (g • augWord q n r k)) =
        C.indicator (fun _ ↦ (1 : ℝ)) (g • r) *
          C.indicator (fun _ ↦ (1 : ℝ)) (g • augWord q n r k) := fun k ↦ by
    by_cases hk : k.1 = 0
    · have hk_eq : k = 0 := Fin.ext hk
      subst hk_eq
      simp only [Fin.val_zero, ↓reduceIte, hr0]
      dsimp only [Set.indicator]; split_ifs <;> norm_num
    · simp [hk]
  have hsq_r :
      (1 - C.indicator (fun _ ↦ (1 : ℝ)) (g • r)) *
        (1 - C.indicator (fun _ ↦ (1 : ℝ)) (g • r)) =
        1 - C.indicator (fun _ ↦ (1 : ℝ)) (g • r) := by
    dsimp only [Set.indicator]; split_ifs <;> norm_num
  set bi := if i.1 = 0 then (1 : ℝ)
    else C.indicator (fun _ ↦ (1 : ℝ)) (g • augWord q n r i)
  set bj := if j.1 = 0 then (1 : ℝ)
    else C.indicator (fun _ ↦ (1 : ℝ)) (g • augWord q n r j)
  set zr := C.indicator (fun _ ↦ (1 : ℝ)) (g • r)
  calc bi * bj -
        (zr * C.indicator (fun _ ↦ (1 : ℝ)) (g • augWord q n r i)) *
          (zr * C.indicator (fun _ ↦ (1 : ℝ)) (g • augWord q n r j))
      = bi * bj - (zr * bi) * (zr * bj) := by rw [← hind_r i, ← hind_r j]
    _ = (1 - zr * zr) * bi * bj := by ring
    _ = (1 - zr) * bi * bj := by
          have hzr : zr * zr = zr := by dsimp only [zr, Set.indicator]; split_ifs <;> norm_num
          rw [hzr]
    _ = ((1 - zr) * (1 - zr)) * bi * bj := by rw [hsq_r]
    _ = ((1 - zr) * bi) * ((1 - zr) * bj) := by ring

private theorem posSemidef_rankOne {m : ℕ} (u : Fin m → ℝ) :
    (Matrix.of fun i j : Fin m ↦ u i * u j).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
  · ext i j; simp [mul_comm]
  · simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial]
    have hsq : ∑ i : Fin m, z i * ∑ j : Fin m, u i * u j * z j = (∑ i : Fin m, z i * u i) ^ 2 := by
      calc ∑ i : Fin m, z i * ∑ j : Fin m, u i * u j * z j
          = ∑ i : Fin m, (z i * u i) * ∑ j : Fin m, z j * u j := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ i : Fin m, z i * u i) ^ 2 := by rw [← Finset.sum_mul, sq]
    rw [hsq]
    exact sq_nonneg _

private theorem posSemidef_sum {ι n : Type*} (s : Finset ι)
    (f : ι → Matrix n n ℝ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Positive-semidefiniteness of the cubic moment block $M_1(r)$ at `orbitCodePoint q n C`. -/
theorem orbitBlockM1_posSemidef (q n : ℕ) (C : Set (Fin n → Fin q)) (r : HammingWord q n) :
    ((0 : Matrix (Fin (1 + q ^ n)) (Fin (1 + q ^ n)) ℝ) +
      ∑ v, orbitCodePoint q n C v • orbitBlockM1Coeff q n r v).PosSemidef := by
  have hG_nn : (0 : ℝ) ≤ (Fintype.card (HammingAut q n) : ℝ)⁻¹ := by positivity
  let u₁ (g : HammingAut q n) (k : Fin (1 + q ^ n)) : ℝ :=
    C.indicator (fun _ ↦ (1 : ℝ)) (g • r) *
      C.indicator (fun _ ↦ (1 : ℝ)) (g • augWord q n r k)
  have hmat :
      (0 : Matrix (Fin (1 + q ^ n)) (Fin (1 + q ^ n)) ℝ) +
          ∑ v, orbitCodePoint q n C v • orbitBlockM1Coeff q n r v =
        (Fintype.card (HammingAut q n) : ℝ)⁻¹ •
          ∑ g : HammingAut q n, Matrix.of fun i j ↦ u₁ g i * u₁ g j := by
    ext i j
    rw [zero_add, sum_M1_entry]
    simp [Matrix.smul_apply, Matrix.sum_apply, u₁]
  rw [hmat]
  exact (posSemidef_sum _ _ fun g _ ↦ posSemidef_rankOne (u₁ g)).smul hG_nn

/-- Positive-semidefiniteness of the complementary localizing block $M_0(r)$ (with nonzero
constant entry $E_{0,0}$) at `orbitCodePoint q n C`. -/
theorem orbitBlockM0_posSemidef (q n : ℕ) (C : Set (Fin n → Fin q)) (r : HammingWord q n) :
    (orbitBlockM0Const q n +
      ∑ v, orbitCodePoint q n C v • orbitBlockM0Coeff q n r v).PosSemidef := by
  have hG_nn : (0 : ℝ) ≤ (Fintype.card (HammingAut q n) : ℝ)⁻¹ := by positivity
  let u₀ (g : HammingAut q n) (k : Fin (1 + q ^ n)) : ℝ :=
    (1 - C.indicator (fun _ ↦ (1 : ℝ)) (g • r)) *
      (if k.1 = 0 then 1
        else C.indicator (fun _ ↦ (1 : ℝ)) (g • augWord q n r k))
  have hmat :
      orbitBlockM0Const q n + ∑ v, orbitCodePoint q n C v • orbitBlockM0Coeff q n r v =
        (Fintype.card (HammingAut q n) : ℝ)⁻¹ •
          ∑ g : HammingAut q n, Matrix.of fun i j ↦ u₀ g i * u₀ g j := by
    ext i j
    rw [sum_M0_entry]
    simp [Matrix.smul_apply, Matrix.sum_apply, u₀]
  rw [hmat]
  exact (posSemidef_sum _ _ fun g _ ↦ posSemidef_rankOne (u₀ g)).smul hG_nn

end TripleOrbits

end Papers.arxiv_2608_19872
