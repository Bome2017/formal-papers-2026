module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Magnot, "A Lorentzian
   SU(3)-covariant noncommutative KP hierarchy and hypercomplex gauge fields", arXiv:2601.17105
   (v1), https://arxiv.org/abs/2601.17105. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_17105.PseudoDiffOp
public import Papers.arxiv_2601_17105.PseudoDiffAdjoint

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Noncommutative KP Hierarchy, Zero-Curvature Equations, and BKP/CKP Reductions

This module formalizes the formal KP hierarchy, Zakharov--Shabat zero-curvature compatibility,
automorphism covariance, and B-type / C-type reductions on $\Psi(A, D)$ from Jean-Pierre Magnot,
*"A Lorentzian $SU(3)$-covariant noncommutative KP hierarchy and hypercomplex gauge fields"*,
`arXiv:2601.17105v1` (Sections 1, 3.2, 6.2, and 6.3).

## Main declarations

- `IsKPLaxOperator`, `kpGenerator`, `kpNegRemainder`, and
  `pow_succ_eq_kpGenerator_add_kpNegRemainder`: KP-type Lax operators
  $L = D + \sum_{k \ge 1} U_k D^{-k}$ and Zakharov--Shabat generators $B_{n+1} = (L^{n+1})_+$
  (`Section 1`, `Section 3.2.1`).
- `SatisfiesKPHierarchy`, `liftDeriv_pow_of_laxFlow`, `kpFlowOp`,
  `zakharov_shabat_zero_curvature`, and `kpFlowOp_comm`: the noncommutative KP Lax equations
  $\partial_{t_n} L = [B_n, L]$ and pairwise commutativity $[\mathcal{D}_n, \mathcal{D}_m] = 0$
  (`Section 1`, `Section 3.2.2`).
- `PseudoDiffOp.mapRingEquiv` and `satisfiesKPHierarchy_mapRingEquiv`: coefficientwise lifting of
  $D$-commuting ring automorphisms of $A$ to $\Psi(A, D)$ and covariance of KP flows
  (`Sections 3.3, 4.3, 6.3`).
- `IsCTypeLax`, `isCTypeLax_coeff`, `star_kpGenerator_odd_of_isCTypeLax`,
  `cType_preserved_of_odd_flow`, and `isCTypeLax_mapRingEquiv`: C-type (CKP-like) skew-adjoint
  reduction $L^\dagger = -L$ (`Section 6.3`, `Proposition 6.2`, `Remark 6.4`).
- `IsBTypeLax`, `isBTypeLax_coeff`, `star_posPart_of_bType`, `star_strictPosPart_of_bType`,
  `bType_preserved_of_odd_strictPos_flow`, `bType_odd_flow_remainder`, and
  `isBTypeLax_mapRingEquiv`: B-type (BKP-like) twisted skew-adjoint reduction
  $L^\dagger = -D L D^{-1}$ (`Section 6.2`, `Proposition 6.1`, `Remark 6.3`).

## Source correspondence

- Jean-Pierre Magnot, *"A Lorentzian $SU(3)$-covariant noncommutative KP hierarchy and
  hypercomplex gauge fields"*, `arXiv:2601.17105v1`, Section 1 (pp. 3--4), Section 3.2
  (`\eqref{eq:Lax-quat-time}`, `\eqref{eq:quat-time-KP}`), Section 6.2
  (`\eqref{eq:B-type-constraint}`, Proposition 6.1, Remark 6.3), and Section 6.3
  (`\eqref{eq:C-type-constraint}`, Proposition 6.2, Remark 6.4).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_17105

open Finset PseudoDiffOp

/-! ### 1. KP Lax Operators and Zakharov–Shabat Generators -/

section KPLax

variable {A : Type*} [Ring A] {D : RingDerivation A}

/-- A formal pseudodifferential operator `L : PseudoDiffOp D` is a KP-type Lax operator if its
leading term is `1 * D^1` and all coefficients of order `k > 1` vanish (`\eqref{eq:Lax-quat-time}`).
-/
def IsKPLaxOperator (L : PseudoDiffOp D) : Prop :=
  L.coeff 1 = 1 ∧ ∀ k : ℤ, 1 < k → L.coeff k = 0

theorem isKPLaxOperator_def (L : PseudoDiffOp D) :
    IsKPLaxOperator L ↔ L.coeff 1 = 1 ∧ ∀ k : ℤ, 1 < k → L.coeff k = 0 :=
  Iff.rfl

theorem IsKPLaxOperator.coeff_one {L : PseudoDiffOp D} (hL : IsKPLaxOperator L) :
    L.coeff 1 = 1 :=
  hL.1

theorem IsKPLaxOperator.coeff_of_one_lt {L : PseudoDiffOp D} (hL : IsKPLaxOperator L)
    {k : ℤ} (hk : 1 < k) : L.coeff k = 0 :=
  hL.2 k hk

/-- The pure derivation `D = dPow 1` is a KP-type Lax operator. -/
theorem isKPLaxOperator_dPow_one : IsKPLaxOperator (dPow (D := D) 1) := by
  refine ⟨rfl, fun k hk ↦ ?_⟩
  simp [ne_of_gt hk]

/-- For a KP Lax operator `L`, the `(m + 1)`-st power `L ^ (m + 1)` vanishes above order `m + 1`
and has leading coefficient `1` at order `m + 1`. -/
theorem IsKPLaxOperator.pow_succ_leading {L : PseudoDiffOp D} (hL : IsKPLaxOperator L) (m : ℕ) :
    (L ^ (m + 1)).coeff ((m + 1 : ℕ) : ℤ) = 1 ∧
      ∀ k : ℤ, ((m + 1 : ℕ) : ℤ) < k → (L ^ (m + 1)).coeff k = 0 := by
  induction m with
  | zero =>
    rw [pow_one]
    exact hL
  | succ m ih =>
    rcases ih with ⟨ih_top, ih_bdd⟩
    have hpow : L ^ (m + 1 + 1) = L ^ (m + 1) * L := pow_succ L (m + 1)
    have hbdd : ∀ k : ℤ, ((m + 1 + 1 : ℕ) : ℤ) < k → (L ^ (m + 1 + 1)).coeff k = 0 := by
      intro k hk
      rw [hpow]
      refine coeff_mul_bddAbove (L ^ (m + 1)) L ih_bdd hL.2 ?_
      push_cast at hk ⊢
      omega
    refine ⟨?_, hbdd⟩
    rw [hpow, coeff_mul_eq (L ^ (m + 1)) L ih_bdd hL.2 ((m + 1 + 1 : ℕ) : ℤ)]
    have hsub1 : ((m + 1 + 1 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    have hsub2 : ((m + 1 + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) = 1 := by push_cast; ring
    rw [hsub1, hsub2, Finset.Icc_self, Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton]
    have hle : ((m + 1 + 1 : ℕ) : ℤ) ≤ ((m + 1 : ℕ) : ℤ) + 1 := by push_cast; omega
    have hzero : (((m + 1 : ℕ) : ℤ) + 1 - ((m + 1 + 1 : ℕ) : ℤ)).toNat = 0 := by
      push_cast; omega
    simp only [hle, ↓reduceIte, hzero, gbinom_zero, Function.iterate_zero, id_eq, hL.1,
      _root_.mul_one, one_smul]
    simpa using ih_top

/-- The `(n + 1)`-st Zakharov--Shabat generator `B_{n+1} = (L^{n+1})_+` (`Section 3.2.1`). -/
noncomputable def kpGenerator (L : PseudoDiffOp D) (n : ℕ) : PseudoDiffOp D :=
  posPart (L ^ (n + 1))

/-- The `(n + 1)`-st strictly negative remainder `R_{n+1} = (L^{n+1})_-`. -/
noncomputable def kpNegRemainder (L : PseudoDiffOp D) (n : ℕ) : PseudoDiffOp D :=
  negPart (L ^ (n + 1))

theorem kpGenerator_def (L : PseudoDiffOp D) (n : ℕ) :
    kpGenerator L n = posPart (L ^ (n + 1)) :=
  rfl

theorem kpNegRemainder_def (L : PseudoDiffOp D) (n : ℕ) :
    kpNegRemainder L n = negPart (L ^ (n + 1)) :=
  rfl

@[simp]
theorem kpGenerator_zero (L : PseudoDiffOp D) : kpGenerator L 0 = posPart L := by
  simp [kpGenerator]

@[simp]
theorem kpNegRemainder_zero (L : PseudoDiffOp D) : kpNegRemainder L 0 = negPart L := by
  simp [kpNegRemainder]

/-- Decomposition `L ^ (n + 1) = B_{n+1} + R_{n+1}` into differential and negative parts. -/
theorem pow_succ_eq_kpGenerator_add_kpNegRemainder (L : PseudoDiffOp D) (n : ℕ) :
    L ^ (n + 1) = kpGenerator L n + kpNegRemainder L n :=
  eq_posPart_add_negPart (L ^ (n + 1))

/-- Commutator identity `[B_{n+1}, L] = [L, R_{n+1}]` resulting from `[L^{n+1}, L] = 0`. -/
theorem kpGenerator_comm_self_eq_negRemainder (L : PseudoDiffOp D) (n : ℕ) :
    kpGenerator L n * L - L * kpGenerator L n =
      L * kpNegRemainder L n - kpNegRemainder L n * L := by
  have hcomm : L ^ (n + 1) * L = L * L ^ (n + 1) := (Commute.pow_self L (n + 1)).eq
  rw [pow_succ_eq_kpGenerator_add_kpNegRemainder L n] at hcomm
  have hexp :
      kpGenerator L n * L + kpNegRemainder L n * L =
        L * kpGenerator L n + L * kpNegRemainder L n := by
    simpa [_root_.add_mul, _root_.mul_add] using hcomm
  calc
    kpGenerator L n * L - L * kpGenerator L n
        = (kpGenerator L n * L + kpNegRemainder L n * L) -
            kpNegRemainder L n * L - L * kpGenerator L n := by abel
    _ = (L * kpGenerator L n + L * kpNegRemainder L n) -
            kpNegRemainder L n * L - L * kpGenerator L n := by rw [hexp]
    _ = L * kpNegRemainder L n - kpNegRemainder L n * L := by abel

end KPLax

/-! ### 2. Noncommutative KP Hierarchy and Zakharov–Shabat Compatibility -/

section KPHierarchy

variable {A : Type*} [Ring A] {D : RingDerivation A}

/-- A pseudodifferential operator `L` satisfies the noncommutative KP hierarchy with respect to
a family of `D`-commuting derivations `dt : ℕ → RingDerivation A` if `dt_{n+1} L = [B_{n+1}, L]`
for every `n : ℕ` (`\eqref{eq:quat-time-KP}`). -/
def SatisfiesKPHierarchy (dt : ℕ → RingDerivation A)
    (hcomm : ∀ n a, dt n (D a) = D (dt n a)) (L : PseudoDiffOp D) : Prop :=
  ∀ n : ℕ, liftDeriv (dt n) (hcomm n) L = kpGenerator L n * L - L * kpGenerator L n

theorem satisfiesKPHierarchy_def (dt : ℕ → RingDerivation A)
    (hcomm : ∀ n a, dt n (D a) = D (dt n a)) (L : PseudoDiffOp D) :
    SatisfiesKPHierarchy dt hcomm L ↔
      ∀ n : ℕ, liftDeriv (dt n) (hcomm n) L = kpGenerator L n * L - L * kpGenerator L n :=
  Iff.rfl

/-- Leibniz induction for Lax equations: if `d L = [B, L]`, then `d (L ^ m) = [B, L ^ m]` for all
`m : ℕ`. -/
theorem liftDeriv_pow_of_laxFlow (d : RingDerivation A) (hcomm : ∀ a : A, d (D a) = D (d a))
    (L B : PseudoDiffOp D) (hL : liftDeriv d hcomm L = B * L - L * B) (m : ℕ) :
    liftDeriv d hcomm (L ^ m) = B * L ^ m - L ^ m * B := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [pow_succ, (liftDeriv d hcomm).leibniz, ih, hL]
    noncomm_ring

/-- The covariant Lax-flow operator `\mathcal{D}_{n+1}(P) = \partial_{t_{n+1}} P - [B_{n+1}, P]`
used in the Zakharov--Shabat zero-curvature formulation (`Section 1`, `Section 3.2.2`). -/
noncomputable def kpFlowOp (dt : ℕ → RingDerivation A) (hcomm : ∀ n a, dt n (D a) = D (dt n a))
    (L : PseudoDiffOp D) (n : ℕ) (P : PseudoDiffOp D) : PseudoDiffOp D :=
  liftDeriv (dt n) (hcomm n) P - (kpGenerator L n * P - P * kpGenerator L n)

@[simp]
theorem kpFlowOp_apply (dt : ℕ → RingDerivation A) (hcomm : ∀ n a, dt n (D a) = D (dt n a))
    (L : PseudoDiffOp D) (n : ℕ) (P : PseudoDiffOp D) :
    kpFlowOp dt hcomm L n P =
      liftDeriv (dt n) (hcomm n) P - (kpGenerator L n * P - P * kpGenerator L n) :=
  rfl

/-- Helper identity expressing `liftDeriv (dt n) (hcomm n) (kpGenerator L m)` via differential and
negative parts of `L ^ (m + 1)`. -/
private theorem liftDeriv_kpGenerator_eq (dt : ℕ → RingDerivation A)
    (hcomm : ∀ n a, dt n (D a) = D (dt n a)) (L : PseudoDiffOp D)
    (hKP : SatisfiesKPHierarchy dt hcomm L) (n m : ℕ) :
    liftDeriv (dt n) (hcomm n) (kpGenerator L m) =
      (kpGenerator L n * kpGenerator L m - kpGenerator L m * kpGenerator L n) +
        posPart (kpGenerator L n * kpNegRemainder L m - kpNegRemainder L m * kpGenerator L n) := by
  have hpow := liftDeriv_pow_of_laxFlow (dt n) (hcomm n) L (kpGenerator L n) (hKP n) (m + 1)
  rw [kpGenerator_def, liftDeriv_posPart, hpow]
  have hsplit :
      kpGenerator L n * L ^ (m + 1) - L ^ (m + 1) * kpGenerator L n =
        (kpGenerator L n * kpGenerator L m - kpGenerator L m * kpGenerator L n) +
          (kpGenerator L n * kpNegRemainder L m - kpNegRemainder L m * kpGenerator L n) := by
    rw [pow_succ_eq_kpGenerator_add_kpNegRemainder L m]
    noncomm_ring
  rw [hsplit, posPart_add, posPart_sub, kpGenerator_def, kpGenerator_def,
    posPart_mul_posPart, posPart_mul_posPart]

/-- **Zakharov--Shabat zero-curvature theorem** (`Section 1`, `Section 3.2.2`): for any solution
`L` of the noncommutative KP hierarchy with pairwise commuting derivations `dt n`, the generators
`B_n = kpGenerator L n` satisfy `\partial_{t_n} B_m - \partial_{t_m} B_n - [B_n, B_m] = 0`. -/
theorem zakharov_shabat_zero_curvature (dt : ℕ → RingDerivation A)
    (hcomm : ∀ n a, dt n (D a) = D (dt n a))
    (L : PseudoDiffOp D) (hKP : SatisfiesKPHierarchy dt hcomm L) (n m : ℕ) :
    liftDeriv (dt n) (hcomm n) (kpGenerator L m) -
      liftDeriv (dt m) (hcomm m) (kpGenerator L n) -
      (kpGenerator L n * kpGenerator L m - kpGenerator L m * kpGenerator L n) = 0 := by
  have hpow_comm :
      (L ^ (n + 1)) * (L ^ (m + 1)) - (L ^ (m + 1)) * (L ^ (n + 1)) = 0 :=
    sub_eq_zero.mpr (Commute.pow_pow rfl (n + 1) (m + 1))
  rw [pow_succ_eq_kpGenerator_add_kpNegRemainder L n,
    pow_succ_eq_kpGenerator_add_kpNegRemainder L m] at hpow_comm
  have hdecomp :
      (kpGenerator L n * kpGenerator L m - kpGenerator L m * kpGenerator L n) +
        (kpGenerator L n * kpNegRemainder L m - kpNegRemainder L m * kpGenerator L n) +
        (kpNegRemainder L n * kpGenerator L m - kpGenerator L m * kpNegRemainder L n) +
        (kpNegRemainder L n * kpNegRemainder L m - kpNegRemainder L m * kpNegRemainder L n) =
        0 := by
    calc
      _ = (kpGenerator L n + kpNegRemainder L n) * (kpGenerator L m + kpNegRemainder L m) -
            (kpGenerator L m + kpNegRemainder L m) * (kpGenerator L n + kpNegRemainder L n) := by
          noncomm_ring
      _ = 0 := hpow_comm
  have hpos := congr_arg PseudoDiffOp.posPart hdecomp
  rw [posPart_add, posPart_add, posPart_add, PseudoDiffOp.posPart_zero] at hpos
  have hBB :
      posPart (kpGenerator L n * kpGenerator L m - kpGenerator L m * kpGenerator L n) =
        kpGenerator L n * kpGenerator L m - kpGenerator L m * kpGenerator L n := by
    rw [posPart_sub, kpGenerator_def, kpGenerator_def, posPart_mul_posPart, posPart_mul_posPart]
  have hRR :
      posPart (kpNegRemainder L n * kpNegRemainder L m - kpNegRemainder L m * kpNegRemainder L n) =
        0 := by
    rw [posPart_sub, kpNegRemainder_def, kpNegRemainder_def, negPart_mul_negPart,
      negPart_mul_negPart, sub_self]
  rw [hBB, hRR, add_zero] at hpos
  have h1 := liftDeriv_kpGenerator_eq dt hcomm L hKP n m
  have h2 := liftDeriv_kpGenerator_eq dt hcomm L hKP m n
  have hneg_swap :
      posPart (kpGenerator L m * kpNegRemainder L n - kpNegRemainder L n * kpGenerator L m) =
        -posPart (kpNegRemainder L n * kpGenerator L m - kpGenerator L m * kpNegRemainder L n) := by
    rw [← PseudoDiffOp.posPart_neg]
    congr 1
    abel
  rw [hneg_swap] at h2
  calc
    liftDeriv (dt n) (hcomm n) (kpGenerator L m) -
        liftDeriv (dt m) (hcomm m) (kpGenerator L n) -
        (kpGenerator L n * kpGenerator L m - kpGenerator L m * kpGenerator L n)
      = ((kpGenerator L n * kpGenerator L m - kpGenerator L m * kpGenerator L n) +
          posPart (kpGenerator L n * kpNegRemainder L m - kpNegRemainder L m * kpGenerator L n)) -
          ((kpGenerator L m * kpGenerator L n - kpGenerator L n * kpGenerator L m) +
            -posPart (kpNegRemainder L n * kpGenerator L m -
              kpGenerator L m * kpNegRemainder L n)) -
          (kpGenerator L n * kpGenerator L m - kpGenerator L m * kpGenerator L n) := by
        rw [h1, h2]
    _ = (kpGenerator L n * kpGenerator L m - kpGenerator L m * kpGenerator L n) +
          posPart (kpGenerator L n * kpNegRemainder L m - kpNegRemainder L m * kpGenerator L n) +
          posPart (kpNegRemainder L n * kpGenerator L m -
            kpGenerator L m * kpNegRemainder L n) := by
        abel
    _ = 0 := hpos

/-- Operator form `[\mathcal{D}_n, \mathcal{D}_m] = 0` of the Zakharov--Shabat compatibility
condition (`Section 1`, `Section 3.2.2`). -/
theorem kpFlowOp_comm (dt : ℕ → RingDerivation A)
    (hcomm : ∀ n a, dt n (D a) = D (dt n a))
    (hdt_comm : ∀ n m a, dt n (dt m a) = dt m (dt n a))
    (L : PseudoDiffOp D) (hKP : SatisfiesKPHierarchy dt hcomm L)
    (n m : ℕ) (P : PseudoDiffOp D) :
    kpFlowOp dt hcomm L n (kpFlowOp dt hcomm L m P) =
      kpFlowOp dt hcomm L m (kpFlowOp dt hcomm L n P) := by
  have hzs := zakharov_shabat_zero_curvature dt hcomm L hKP n m
  have hd_comm :
      liftDeriv (dt n) (hcomm n) (liftDeriv (dt m) (hcomm m) P) =
        liftDeriv (dt m) (hcomm m) (liftDeriv (dt n) (hcomm n) P) :=
    liftDeriv_comm (hcomm n) (hcomm m) (hdt_comm n m) P
  let dn := liftDeriv (dt n) (hcomm n)
  let dm := liftDeriv (dt m) (hcomm m)
  let Bn := kpGenerator L n
  let Bm := kpGenerator L m
  change dn (dm P - (Bm * P - P * Bm)) - (Bn * (dm P - (Bm * P - P * Bm)) -
      (dm P - (Bm * P - P * Bm)) * Bn) =
    dm (dn P - (Bn * P - P * Bn)) - (Bm * (dn P - (Bn * P - P * Bn)) -
      (dn P - (Bn * P - P * Bn)) * Bm)
  rw [map_sub, map_sub, dn.leibniz, dn.leibniz, map_sub, map_sub, dm.leibniz, dm.leibniz]
  have hd_comm' : dn (dm P) = dm (dn P) := hd_comm
  have hzs' : dn Bm - dm Bn - (Bn * Bm - Bm * Bn) = 0 := hzs
  calc
    dn (dm P) - (dn Bm * P + Bm * dn P - (dn P * Bm + P * dn Bm)) -
        (Bn * (dm P - (Bm * P - P * Bm)) - (dm P - (Bm * P - P * Bm)) * Bn)
      = (dn (dm P) - dm (dn P)) - (dn Bm - dm Bn - (Bn * Bm - Bm * Bn)) * P +
          P * (dn Bm - dm Bn - (Bn * Bm - Bm * Bn)) +
          (dm (dn P) - (dm Bn * P + Bn * dm P - (dm P * Bn + P * dm Bn)) -
            (Bm * (dn P - (Bn * P - P * Bn)) - (dn P - (Bn * P - P * Bn)) * Bm)) := by
        noncomm_ring
    _ = 0 - 0 * P + P * 0 +
          (dm (dn P) - (dm Bn * P + Bn * dm P - (dm P * Bn + P * dm Bn)) -
            (Bm * (dn P - (Bn * P - P * Bn)) - (dn P - (Bn * P - P * Bn)) * Bm)) := by
        rw [sub_eq_zero.mpr hd_comm', hzs']
    _ = dm (dn P) - (dm Bn * P + Bn * dm P - (dm P * Bn + P * dm Bn)) -
          (Bm * (dn P - (Bn * P - P * Bn)) - (dn P - (Bn * P - P * Bn)) * Bm) := by
        noncomm_ring

end KPHierarchy

/-! ### 3. Automorphism Covariance on $\Psi(A, D)$ -/

section AutomorphismCovariance

variable {A : Type*} [Ring A] {D : RingDerivation A}

/-- Coefficientwise lifting of a ring isomorphism `α : A ≃+* A` commuting with `D`
(`∀ a, α (D a) = D (α a)`) to a ring automorphism of `PseudoDiffOp D` (`Sections 3.3, 4.3, 6.3`).
-/
noncomputable def PseudoDiffOp.mapRingEquiv (α : A ≃+* A)
    (hD : ∀ a : A, α (D a) = D (α a)) : PseudoDiffOp D ≃+* PseudoDiffOp D where
  toFun P :=
    { coeff := fun k ↦ α (P.coeff k)
      bddAbove := by
        rcases P.bddAbove with ⟨N, hN⟩
        exact ⟨N, fun k hk ↦ by rw [hN k hk, map_zero]⟩ }
  invFun P :=
    { coeff := fun k ↦ α.symm (P.coeff k)
      bddAbove := by
        rcases P.bddAbove with ⟨N, hN⟩
        exact ⟨N, fun k hk ↦ by rw [hN k hk, map_zero]⟩ }
  left_inv P := by ext k; exact α.symm_apply_apply (P.coeff k)
  right_inv P := by ext k; exact α.apply_symm_apply (P.coeff k)
  map_mul' P Q := by
    have hD_iter : ∀ (j : ℕ) (a : A), α ((D^[j]) a) = (D^[j]) (α a) := fun j a ↦
      Function.Commute.iterate_right hD j a
    rcases P.bddAbove with ⟨N, hN⟩
    rcases Q.bddAbove with ⟨M, hM⟩
    have hαN : ∀ r : ℤ, N < r → α (P.coeff r) = 0 := fun r hr ↦ by rw [hN r hr, map_zero]
    have hαM : ∀ s : ℤ, M < s → α (Q.coeff s) = 0 := fun s hs ↦ by rw [hM s hs, map_zero]
    ext k
    change α ((P * Q).coeff k) = _
    rw [coeff_mul_eq P Q hN hM k, coeff_mul_eq _ _ hαN hαM k, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hks : k ≤ r + s
    · simp only [hks, ↓reduceIte, map_zsmul, map_mul, hD_iter]
    · simp [hks]
  map_add' P Q := by ext k; exact α.map_add (P.coeff k) (Q.coeff k)

@[simp]
theorem PseudoDiffOp.coeff_mapRingEquiv (α : A ≃+* A) (hD : ∀ a : A, α (D a) = D (α a))
    (P : PseudoDiffOp D) (k : ℤ) :
    (PseudoDiffOp.mapRingEquiv α hD P).coeff k = α (P.coeff k) :=
  rfl

@[simp]
theorem PseudoDiffOp.mapRingEquiv_ofCoeff (α : A ≃+* A) (hD : ∀ a : A, α (D a) = D (α a))
    (a : A) :
    PseudoDiffOp.mapRingEquiv α hD (ofCoeff a) = ofCoeff (α a) := by
  ext k
  simp [apply_ite α]

@[simp]
theorem PseudoDiffOp.mapRingEquiv_dPow (α : A ≃+* A) (hD : ∀ a : A, α (D a) = D (α a))
    (m : ℤ) :
    PseudoDiffOp.mapRingEquiv α hD (dPow m) = dPow m := by
  ext k
  simp [apply_ite α]

@[simp]
theorem PseudoDiffOp.mapRingEquiv_posPart (α : A ≃+* A) (hD : ∀ a : A, α (D a) = D (α a))
    (P : PseudoDiffOp D) :
    PseudoDiffOp.mapRingEquiv α hD (posPart P) = posPart (PseudoDiffOp.mapRingEquiv α hD P) := by
  ext k
  simp [apply_ite α]

@[simp]
theorem PseudoDiffOp.mapRingEquiv_negPart (α : A ≃+* A) (hD : ∀ a : A, α (D a) = D (α a))
    (P : PseudoDiffOp D) :
    PseudoDiffOp.mapRingEquiv α hD (negPart P) = negPart (PseudoDiffOp.mapRingEquiv α hD P) := by
  ext k
  simp [apply_ite α]

@[simp]
theorem PseudoDiffOp.mapRingEquiv_strictPosPart (α : A ≃+* A) (hD : ∀ a : A, α (D a) = D (α a))
    (P : PseudoDiffOp D) :
    PseudoDiffOp.mapRingEquiv α hD (strictPosPart P) =
      strictPosPart (PseudoDiffOp.mapRingEquiv α hD P) := by
  ext k
  simp [apply_ite α]

@[simp]
theorem PseudoDiffOp.mapRingEquiv_constTerm (α : A ≃+* A) (hD : ∀ a : A, α (D a) = D (α a))
    (P : PseudoDiffOp D) :
    constTerm (PseudoDiffOp.mapRingEquiv α hD P) = α (constTerm P) :=
  rfl

/-- `mapRingEquiv` commutes with the Zakharov--Shabat generators `kpGenerator`. -/
theorem mapRingEquiv_kpGenerator (α : A ≃+* A) (hD : ∀ a : A, α (D a) = D (α a))
    (L : PseudoDiffOp D) (n : ℕ) :
    PseudoDiffOp.mapRingEquiv α hD (kpGenerator L n) =
      kpGenerator (PseudoDiffOp.mapRingEquiv α hD L) n := by
  rw [kpGenerator_def, kpGenerator_def, PseudoDiffOp.mapRingEquiv_posPart, map_pow]

/-- `mapRingEquiv` commutes with the negative remainders `kpNegRemainder`. -/
theorem mapRingEquiv_kpNegRemainder (α : A ≃+* A) (hD : ∀ a : A, α (D a) = D (α a))
    (L : PseudoDiffOp D) (n : ℕ) :
    PseudoDiffOp.mapRingEquiv α hD (kpNegRemainder L n) =
      kpNegRemainder (PseudoDiffOp.mapRingEquiv α hD L) n := by
  rw [kpNegRemainder_def, kpNegRemainder_def, PseudoDiffOp.mapRingEquiv_negPart, map_pow]

/-- `mapRingEquiv` commutes with `liftDeriv d hcomm` whenever `α` commutes with `d`. -/
theorem PseudoDiffOp.mapRingEquiv_liftDeriv (α : A ≃+* A) (hD : ∀ a : A, α (D a) = D (α a))
    (d : RingDerivation A) (hcomm : ∀ a : A, d (D a) = D (d a))
    (hd : ∀ a : A, α (d a) = d (α a)) (P : PseudoDiffOp D) :
    PseudoDiffOp.mapRingEquiv α hD (liftDeriv d hcomm P) =
      liftDeriv d hcomm (PseudoDiffOp.mapRingEquiv α hD P) := by
  ext k
  exact hd (P.coeff k)

/-- `mapRingEquiv` preserves the KP Lax operator condition. -/
theorem isKPLaxOperator_mapRingEquiv (α : A ≃+* A) (hD : ∀ a : A, α (D a) = D (α a))
    (L : PseudoDiffOp D) :
    IsKPLaxOperator (PseudoDiffOp.mapRingEquiv α hD L) ↔ IsKPLaxOperator L := by
  constructor
  · rintro ⟨h1, hk⟩
    refine ⟨α.injective (h1.trans (map_one α).symm), fun k hgt ↦ ?_⟩
    exact α.injective ((hk k hgt).trans (map_zero α).symm)
  · rintro ⟨h1, hk⟩
    refine ⟨?_, fun k hgt ↦ ?_⟩
    · change α (L.coeff 1) = 1
      rw [h1, map_one]
    · change α (L.coeff k) = 0
      rw [hk k hgt, map_zero]

/-- **Automorphism covariance of the noncommutative KP hierarchy** (`Sections 3.3, 4.3, 6.3`):
any ring automorphism `α : A ≃+* A` commuting with `D` and all flow derivations `dt n` maps
solutions of the KP hierarchy to solutions. -/
theorem satisfiesKPHierarchy_mapRingEquiv (α : A ≃+* A) (hD : ∀ a : A, α (D a) = D (α a))
    (dt : ℕ → RingDerivation A) (hcomm : ∀ n a, dt n (D a) = D (dt n a))
    (hαdt : ∀ n a, α (dt n a) = dt n (α a))
    (L : PseudoDiffOp D) (hKP : SatisfiesKPHierarchy dt hcomm L) :
    SatisfiesKPHierarchy dt hcomm (PseudoDiffOp.mapRingEquiv α hD L) := by
  intro n
  have hstep := congr_arg (PseudoDiffOp.mapRingEquiv α hD) (hKP n)
  rw [PseudoDiffOp.mapRingEquiv_liftDeriv α hD (dt n) (hcomm n) (hαdt n),
    map_sub, map_mul, map_mul, mapRingEquiv_kpGenerator] at hstep
  exact hstep

end AutomorphismCovariance

/-! ### 4. C-Type (CKP-Like) Reductions (`Section 6.3`) -/

section CTypeReduction

variable {A : Type*} [Ring A] [StarRing A] {D : RingDerivation A}
variable [Fact (∀ a : A, D (star a) = star (D a))]

/-- Lifting a derivation `d` that commutes with `D` and `star` commutes with the formal adjoint
`star` on `PseudoDiffOp D`. -/
theorem liftDeriv_star (d : RingDerivation A) (hcomm : ∀ a : A, d (D a) = D (d a))
    (hd_star : ∀ a : A, d (star a) = star (d a)) (P : PseudoDiffOp D) :
    liftDeriv d hcomm (star P) = star (liftDeriv d hcomm P) := by
  have hd_iter : ∀ (j : ℕ) (a : A), d ((D^[j]) a) = (D^[j]) (d a) := fun j a ↦
    Function.Commute.iterate_right hcomm j a
  rcases P.bddAbove with ⟨N, hN⟩
  have hdN : ∀ m : ℤ, N < m → d (P.coeff m) = 0 := fun m hm ↦ by rw [hN m hm, map_zero]
  ext k
  change d ((starOp P).coeff k) = (starOp (liftDeriv d hcomm P)).coeff k
  rw [coeff_starOp_eq P (N := N) hN k, coeff_starOp_eq (liftDeriv d hcomm P) (N := N) hdN k,
    map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_zsmul, map_zsmul, hd_iter, hd_star]
  rfl

/-- A `★`-ring automorphism `α : A ≃+* A` commuting with `D` commutes with `star` on
`PseudoDiffOp D`. -/
theorem mapRingEquiv_star (α : A ≃+* A) (hD : ∀ a : A, α (D a) = D (α a))
    (hα_star : ∀ a : A, α (star a) = star (α a)) (P : PseudoDiffOp D) :
    PseudoDiffOp.mapRingEquiv α hD (star P) = star (PseudoDiffOp.mapRingEquiv α hD P) := by
  have hD_iter : ∀ (j : ℕ) (a : A), α ((D^[j]) a) = (D^[j]) (α a) := fun j a ↦
    Function.Commute.iterate_right hD j a
  rcases P.bddAbove with ⟨N, hN⟩
  have hαN : ∀ m : ℤ, N < m → α (P.coeff m) = 0 := fun m hm ↦ by rw [hN m hm, map_zero]
  ext k
  change α ((starOp P).coeff k) = (starOp (PseudoDiffOp.mapRingEquiv α hD P)).coeff k
  rw [coeff_starOp_eq P (N := N) hN k,
    coeff_starOp_eq (PseudoDiffOp.mapRingEquiv α hD P) (N := N) hαN k, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_zsmul, map_zsmul, hD_iter, hα_star]
  rfl

/-- C-type (CKP-like) skew-adjointness constraint `L^\dagger = -L` on a Lax operator
(`\eqref{eq:C-type-constraint}`, `Section 6.3`). -/
def IsCTypeLax (L : PseudoDiffOp D) : Prop :=
  star L = -L

theorem isCTypeLax_def (L : PseudoDiffOp D) : IsCTypeLax L ↔ star L = -L :=
  Iff.rfl

/-- Coefficient-level characterization of the C-type constraint `L^\dagger = -L` (`Remark 6.4`). -/
theorem isCTypeLax_coeff (L : PseudoDiffOp D) :
    IsCTypeLax L ↔ ∀ k : ℤ, (star L).coeff k = -L.coeff k := by
  rw [isCTypeLax_def, PseudoDiffOp.ext_iff, funext_iff]
  rfl

/-- For a C-type KP Lax operator, `star (L.coeff 0) = -L.coeff 0`. -/
theorem IsCTypeLax.coeff_zero {L : PseudoDiffOp D} (hL : IsKPLaxOperator L)
    (hC : IsCTypeLax L) : star (L.coeff 0) = -L.coeff 0 := by
  have h0 := (isCTypeLax_coeff L).mp hC 0
  change (starOp L).coeff 0 = -L.coeff 0 at h0
  rw [coeff_starOp_eq L (N := 1) hL.2 0, show (1 - 0 + 1 : ℤ).toNat = 2 by omega,
    Finset.sum_range_succ, Finset.sum_range_one] at h0
  simp only [Nat.cast_zero, add_zero, gbinom_zero, one_smul, Function.iterate_zero, id_eq,
    Nat.cast_one, zero_add, gbinom_one, Function.iterate_one, hL.1, star_one] at h0
  simpa using h0

/-- For a C-type KP Lax operator, `star (L.coeff (-1)) = L.coeff (-1)` (`Remark 6.4`). -/
theorem IsCTypeLax.coeff_neg_one {L : PseudoDiffOp D} (hL : IsKPLaxOperator L)
    (hC : IsCTypeLax L) : star (L.coeff (-1)) = L.coeff (-1) := by
  have hm1 := (isCTypeLax_coeff L).mp hC (-1)
  change (starOp L).coeff (-1) = -L.coeff (-1) at hm1
  rw [coeff_starOp_eq L (N := 1) hL.2 (-1), show (1 - -1 + 1 : ℤ).toNat = 3 by omega,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hm1
  have hg2 : gbinom (-1 + ((2 : ℕ) : ℤ)) 2 = 0 :=
    gbinom_ofNat_eq_zero (n := 1) (j := 2) (by omega)
  simp only [Nat.cast_zero, add_zero, gbinom_zero, one_smul, Function.iterate_zero, id_eq,
    Nat.cast_one, neg_add_cancel, gbinom_zero_succ, zero_smul, smul_zero, hg2, add_zero] at hm1
  have hneg : ((-1 : ℤˣ) ^ (-1 : ℤ)).val • star (L.coeff (-1)) = -star (L.coeff (-1)) := by
    simp
  rw [hneg] at hm1
  exact neg_inj.mp hm1

/-- Under the C-type constraint `star L = -L`, every odd Zakharov--Shabat generator
`B_{2m+1} = (L^{2m+1})_+` is skew-adjoint: `star (kpGenerator L (2 * m)) = -kpGenerator L (2 * m)`.
-/
theorem star_kpGenerator_odd_of_isCTypeLax {L : PseudoDiffOp D} (hC : IsCTypeLax L) (m : ℕ) :
    star (kpGenerator L (2 * m)) = -kpGenerator L (2 * m) := by
  rw [kpGenerator_def, star_posPart, star_pow, hC, Odd.neg_pow ⟨m, rfl⟩,
    PseudoDiffOp.posPart_neg]

/-- Any skew-adjoint generator `B` (`star B = -B`) preserves the C-type constraint `star L + L = 0`
along the Lax flow `d L = [B, L]`. -/
theorem cType_preserved_of_skew_generator (d : RingDerivation A)
    (hcomm : ∀ a : A, d (D a) = D (d a)) (hd_star : ∀ a : A, d (star a) = star (d a))
    {L B : PseudoDiffOp D} (hC : IsCTypeLax L) (hB : star B = -B)
    (hflow : liftDeriv d hcomm L = B * L - L * B) :
    liftDeriv d hcomm (star L + L) = 0 := by
  rw [map_add, liftDeriv_star d hcomm hd_star, hflow, star_sub, star_mul, star_mul, hC, hB]
  noncomm_ring

/-- **Proposition 6.2 (C-type preservation along odd KP flows)** (`Section 6.3`): if `IsCTypeLax L`
and `dt` commutes with `D` and `star`, then the `(2m + 1)`-st KP flow preserves the C-type
constraint `star L + L = 0`. -/
theorem cType_preserved_of_odd_flow (dt : RingDerivation A)
    (hcomm : ∀ a : A, dt (D a) = D (dt a)) (hdt_star : ∀ a : A, dt (star a) = star (dt a))
    {L : PseudoDiffOp D} (hC : IsCTypeLax L) (m : ℕ)
    (hflow : liftDeriv dt hcomm L = kpGenerator L (2 * m) * L - L * kpGenerator L (2 * m)) :
    liftDeriv dt hcomm (star L + L) = 0 :=
  cType_preserved_of_skew_generator dt hcomm hdt_star hC
    (star_kpGenerator_odd_of_isCTypeLax hC m) hflow

/-- Any `★`-ring automorphism `α : A ≃+* A` commuting with `D` preserves `IsCTypeLax`. -/
theorem isCTypeLax_mapRingEquiv (α : A ≃+* A) (hD : ∀ a : A, α (D a) = D (α a))
    (hα_star : ∀ a : A, α (star a) = star (α a)) (L : PseudoDiffOp D) :
    IsCTypeLax (PseudoDiffOp.mapRingEquiv α hD L) ↔ IsCTypeLax L := by
  rw [isCTypeLax_def, isCTypeLax_def, ← mapRingEquiv_star α hD hα_star,
    ← map_neg (PseudoDiffOp.mapRingEquiv α hD)]
  exact (PseudoDiffOp.mapRingEquiv α hD).injective.eq_iff

end CTypeReduction

/-! ### 5. B-Type (BKP-Like) Reductions (`Section 6.2`) -/

section BTypeReduction

variable {A : Type*} [Ring A] [StarRing A] {D : RingDerivation A}
variable [Fact (∀ a : A, D (star a) = star (D a))]

/-- B-type (BKP-like) twisted skew-adjointness constraint `L^\dagger = -D L D^{-1}` on a Lax
operator (`\eqref{eq:B-type-constraint}`, `Section 6.2`). -/
def IsBTypeLax (L : PseudoDiffOp D) : Prop :=
  star L = -(dPow 1 * L * dPow (-1))

theorem isBTypeLax_def (L : PseudoDiffOp D) :
    IsBTypeLax L ↔ star L = -(dPow 1 * L * dPow (-1)) :=
  Iff.rfl

/-- Coefficient-level characterization of the B-type constraint `L^\dagger = -D L D^{-1}`
(`Remark 6.3`): `(star L).coeff k = -(L.coeff k + D (L.coeff (k + 1)))`. -/
theorem isBTypeLax_coeff (L : PseudoDiffOp D) :
    IsBTypeLax L ↔ ∀ k : ℤ, (star L).coeff k = -(L.coeff k + D (L.coeff (k + 1))) := by
  rw [isBTypeLax_def, PseudoDiffOp.ext_iff, funext_iff]
  refine forall_congr' fun k ↦ ?_
  rw [coeff_neg, coeff_dPow_one_mul_dPow_neg_one]

/-- For a B-type KP Lax operator with `L.coeff 0 = 0`, `star (L.coeff (-1)) = L.coeff (-1)`
(`Remark 6.3`). -/
theorem IsBTypeLax.coeff_neg_one {L : PseudoDiffOp D} (hL : IsKPLaxOperator L)
    (hB : IsBTypeLax L) (h0 : L.coeff 0 = 0) : star (L.coeff (-1)) = L.coeff (-1) := by
  have hm1 := (isBTypeLax_coeff L).mp hB (-1)
  change (starOp L).coeff (-1) = -(L.coeff (-1) + D (L.coeff (-1 + 1))) at hm1
  rw [show (-1 : ℤ) + 1 = 0 by ring, h0, map_zero D, add_zero] at hm1
  rw [coeff_starOp_eq L (N := 1) hL.2 (-1), show (1 - -1 + 1 : ℤ).toNat = 3 by omega,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hm1
  have hg2 : gbinom (-1 + ((2 : ℕ) : ℤ)) 2 = 0 :=
    gbinom_ofNat_eq_zero (n := 1) (j := 2) (by omega)
  simp only [Nat.cast_zero, add_zero, gbinom_zero, one_smul, Function.iterate_zero, id_eq,
    Nat.cast_one, neg_add_cancel, gbinom_zero_succ, zero_smul, smul_zero, hg2, add_zero] at hm1
  have hneg : ((-1 : ℤˣ) ^ (-1 : ℤ)).val • star (L.coeff (-1)) = -star (L.coeff (-1)) := by
    simp
  rw [hneg] at hm1
  exact neg_inj.mp hm1

/-- If `star P = -(dPow 1 * P * dPow (-1))`, then `star (posPart P)` equals
`-(dPow 1 * posPart P * dPow (-1)) + ofCoeff (D (constTerm P)) * dPow (-1)`. -/
theorem star_posPart_of_bType {P : PseudoDiffOp D}
    (hP : star P = -(dPow 1 * P * dPow (-1))) :
    star (posPart P) =
      -(dPow 1 * posPart P * dPow (-1)) + ofCoeff (D (constTerm P)) * dPow (-1) := by
  rw [star_posPart, hP, PseudoDiffOp.posPart_neg, posPart_conj_dPow_one]
  abel

/-- Shift operator removing one right factor of `D = dPow 1` from `strictPosPart P`. -/
private def rshiftStrictPos (P : PseudoDiffOp D) : PseudoDiffOp D where
  coeff k := (strictPosPart P).coeff (k + 1)
  bddAbove := by
    rcases (strictPosPart P).bddAbove with ⟨N, hN⟩
    exact ⟨N, fun k hk ↦ hN (k + 1) (by omega)⟩

omit [StarRing A] [Fact (∀ a : A, D (star a) = star (D a))] in
private theorem rshiftStrictPos_posPart (P : PseudoDiffOp D) :
    posPart (rshiftStrictPos P) = rshiftStrictPos P := by
  ext k
  change (if 0 ≤ k then (if 1 ≤ k + 1 then P.coeff (k + 1) else 0) else 0) =
    if 1 ≤ k + 1 then P.coeff (k + 1) else 0
  by_cases hk : 0 ≤ k
  · simp [hk, show 1 ≤ k + 1 by omega]
  · simp [hk, show ¬ 1 ≤ k + 1 by omega]

omit [StarRing A] [Fact (∀ a : A, D (star a) = star (D a))] in
private theorem strictPosPart_eq_rshift_mul_dPow_one (P : PseudoDiffOp D) :
    strictPosPart P = rshiftStrictPos P * dPow 1 := by
  ext k
  rw [coeff_mul_dPow]
  change (strictPosPart P).coeff k = (strictPosPart P).coeff (k - 1 + 1)
  congr 1
  ring

/-- If `star P = -(dPow 1 * P * dPow (-1))`, then the strictly positive differential part
`strictPosPart P` satisfies `star (strictPosPart P) = -(dPow 1 * strictPosPart P * dPow (-1))`
without any constant-term boundary residue (`Section 6.2`, `Proposition 6.1`). -/
theorem star_strictPosPart_of_bType {P : PseudoDiffOp D}
    (hP : star P = -(dPow 1 * P * dPow (-1))) :
    star (strictPosPart P) = -(dPow 1 * strictPosPart P * dPow (-1)) := by
  let S := rshiftStrictPos P
  have hQ : strictPosPart P = S * dPow 1 := strictPosPart_eq_rshift_mul_dPow_one P
  let W := S - star S
  have hW_pos : posPart W = W := by
    change posPart (S - star S) = S - star S
    rw [posPart_sub, ← star_posPart, rshiftStrictPos_posPart]
  have hW_neg : ∀ k : ℤ, k < 0 → W.coeff k = 0 := by
    intro k hk
    rw [← hW_pos, coeff_posPart]
    simp [not_le.mpr hk]
  have hdiff : star (strictPosPart P) + dPow 1 * strictPosPart P * dPow (-1) = dPow 1 * W := by
    have hstar1 : star (dPow (D := D) 1) = -dPow 1 := by
      rw [star_dPow]
      simp
    calc
      star (strictPosPart P) + dPow 1 * strictPosPart P * dPow (-1)
          = star (S * dPow 1) + dPow 1 * (S * dPow 1) * dPow (-1) := by rw [hQ]
      _ = star (dPow 1) * star S + dPow 1 * (S * (dPow 1 * dPow (-1))) := by
          rw [star_mul]
          noncomm_ring
      _ = (-dPow 1) * star S + dPow 1 * S := by
          rw [hstar1, dPow_mul_dPow_neg, _root_.mul_one]
      _ = dPow 1 * (S - star S) := by
          noncomm_ring
  have hvanish_pos : ∀ k : ℤ, 1 ≤ k → (dPow 1 * W).coeff k = 0 := by
    intro k hk
    rw [← hdiff, coeff_add, coeff_dPow_one_mul_dPow_neg_one]
    have hcoeff_star : (star (strictPosPart P)).coeff k = (star P).coeff k := by
      rcases (strictPosPart P).bddAbove with ⟨N₁, hN₁⟩
      rcases P.bddAbove with ⟨N₂, hN₂⟩
      let N := max N₁ N₂
      change (starOp (strictPosPart P)).coeff k = (starOp P).coeff k
      rw [coeff_starOp_eq (strictPosPart P) (N := N)
          (fun m hm ↦ hN₁ m (lt_of_le_of_lt (le_max_left _ _) hm)) k,
        coeff_starOp_eq P (N := N)
          (fun m hm ↦ hN₂ m (lt_of_le_of_lt (le_max_right _ _) hm)) k]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [coeff_strictPosPart, show 1 ≤ k + (j : ℤ) by omega]
    have hP_k := congr_arg (fun X : PseudoDiffOp D ↦ X.coeff k) hP
    rw [coeff_neg, coeff_dPow_one_mul_dPow_neg_one] at hP_k
    rw [hcoeff_star, hP_k]
    simp [coeff_strictPosPart, show 1 ≤ k by omega, show 0 ≤ k by omega]
  rcases W.bddAbove with ⟨N, hN⟩
  have hW_nonneg : ∀ (n : ℕ) (k : ℤ), (N - n : ℤ) < k → W.coeff k = 0 := by
    intro n
    induction n with
    | zero =>
      intro k hk
      exact hN k (by omega)
    | succ n ih =>
      intro k hk
      by_cases hk0 : k < 0
      · exact hW_neg k hk0
      · have hk_ge0 : 0 ≤ k := not_lt.mp hk0
        have hk1_ge1 : 1 ≤ k + 1 := by omega
        have hstep := hvanish_pos (k + 1) hk1_ge1
        have hmul1 : (dPow 1 * W).coeff (k + 1) = W.coeff k + D (W.coeff (k + 1)) := by
          have h := coeff_dPow_one_mul_dPow_neg_one W k
          rw [coeff_mul_dPow, show k - -1 = k + 1 by ring] at h
          exact h
        rw [hmul1, ih (k + 1) (by push_cast at hk ⊢; omega), map_zero D, add_zero] at hstep
        exact hstep
  have hW_zero : W = 0 := by
    ext k
    by_cases hk0 : k < 0
    · exact hW_neg k hk0
    · exact hW_nonneg (N - k + 1).toNat k (by omega)
  rw [hW_zero, PseudoDiffOp.mul_zero] at hdiff
  exact eq_neg_of_add_eq_zero_left hdiff

/-- Any odd power `L ^ (2 * m + 1)` of a B-type Lax operator satisfies the B-type symmetry
`star (L ^ (2 * m + 1)) = -(dPow 1 * L ^ (2 * m + 1) * dPow (-1))`. -/
theorem star_pow_odd_of_isBTypeLax {L : PseudoDiffOp D} (hB : IsBTypeLax L) (m : ℕ) :
    star (L ^ (2 * m + 1)) = -(dPow 1 * L ^ (2 * m + 1) * dPow (-1)) := by
  have hconj_pow : ∀ k : ℕ, (dPow (D := D) 1 * L * dPow (-1)) ^ k =
      dPow 1 * L ^ k * dPow (-1) := by
    intro k
    induction k with
    | zero =>
      simp
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      calc
        (dPow (D := D) 1 * L ^ k * dPow (-1)) * (dPow 1 * L * dPow (-1))
            = dPow 1 * L ^ k * (dPow (-1) * dPow 1) * L * dPow (-1) := by noncomm_ring
        _ = dPow 1 * L ^ k * 1 * L * dPow (-1) := by rw [dPow_neg_mul_dPow]
        _ = dPow 1 * (L ^ k * L) * dPow (-1) := by noncomm_ring
  rw [star_pow, hB, Odd.neg_pow ⟨m, rfl⟩, hconj_pow]

/-- Adjoint relation for the odd KP generator `kpGenerator L (2 * m) = posPart (L ^ (2 * m + 1))`
under the B-type constraint (`Section 6.2`). -/
theorem star_kpGenerator_odd_of_isBTypeLax {L : PseudoDiffOp D} (hB : IsBTypeLax L) (m : ℕ) :
    star (kpGenerator L (2 * m)) =
      -(dPow 1 * kpGenerator L (2 * m) * dPow (-1)) +
        ofCoeff (D (constTerm (L ^ (2 * m + 1)))) * dPow (-1) :=
  star_posPart_of_bType (star_pow_odd_of_isBTypeLax hB m)

/-- Adjoint relation for the strict-differential BKP generator `strictPosPart (L ^ (2 * m + 1))`
under the B-type constraint (`Section 6.2`). -/
theorem star_strictPosPart_pow_odd_of_isBTypeLax {L : PseudoDiffOp D} (hB : IsBTypeLax L) (m : ℕ) :
    star (strictPosPart (L ^ (2 * m + 1))) =
      -(dPow 1 * strictPosPart (L ^ (2 * m + 1)) * dPow (-1)) :=
  star_strictPosPart_of_bType (star_pow_odd_of_isBTypeLax hB m)

/-- General evolution identity for the B-type residual `star L + dPow 1 * L * dPow (-1)` along
a Lax flow `d L = [B, L]`. -/
theorem bType_residual_deriv_of_laxFlow (d : RingDerivation A)
    (hcomm : ∀ a : A, d (D a) = D (d a)) (hd_star : ∀ a : A, d (star a) = star (d a))
    {L B : PseudoDiffOp D} (hB : IsBTypeLax L)
    (hflow : liftDeriv d hcomm L = B * L - L * B) :
    liftDeriv d hcomm (star L + dPow 1 * L * dPow (-1)) =
      (star B + dPow 1 * B * dPow (-1)) * (dPow 1 * L * dPow (-1)) -
        (dPow 1 * L * dPow (-1)) * (star B + dPow 1 * B * dPow (-1)) := by
  let ld := liftDeriv d hcomm
  have hd_conj : ld (dPow 1 * L * dPow (-1)) = dPow 1 * ld L * dPow (-1) := by
    rw [ld.leibniz, ld.leibniz]
    simp [ld]
  rw [map_add, liftDeriv_star d hcomm hd_star, hd_conj, hflow, star_sub, star_mul, star_mul, hB]
  calc
    (-(dPow 1 * L * dPow (-1)) * star B - star B * -(dPow 1 * L * dPow (-1))) +
        dPow 1 * (B * L - L * B) * dPow (-1)
      = (-(dPow 1 * L * dPow (-1)) * star B - star B * -(dPow 1 * L * dPow (-1))) +
          (dPow 1 * B * (dPow (-1) * dPow 1) * L * dPow (-1) -
            dPow 1 * L * (dPow (-1) * dPow 1) * B * dPow (-1)) := by
        rw [dPow_neg_mul_dPow]
        noncomm_ring
    _ = (star B + dPow 1 * B * dPow (-1)) * (dPow 1 * L * dPow (-1)) -
          (dPow 1 * L * dPow (-1)) * (star B + dPow 1 * B * dPow (-1)) := by
        noncomm_ring

/-- **Proposition 6.1 (strict BKP odd flows)** (`Section 6.2`): along the odd flow generated by
`strictPosPart (L ^ (2 * m + 1))`, the B-type constraint `star L + dPow 1 * L * dPow (-1) = 0` is
preserved unconditionally. -/
theorem bType_preserved_of_odd_strictPos_flow (dt : RingDerivation A)
    (hcomm : ∀ a : A, dt (D a) = D (dt a)) (hdt_star : ∀ a : A, dt (star a) = star (dt a))
    {L : PseudoDiffOp D} (hB : IsBTypeLax L) (m : ℕ)
    (hflow : liftDeriv dt hcomm L =
      strictPosPart (L ^ (2 * m + 1)) * L - L * strictPosPart (L ^ (2 * m + 1))) :
    liftDeriv dt hcomm (star L + dPow 1 * L * dPow (-1)) = 0 := by
  rw [bType_residual_deriv_of_laxFlow dt hcomm hdt_star hB hflow,
    star_strictPosPart_pow_odd_of_isBTypeLax hB m]
  simp

/-- **Proposition 6.1 (residue formula for odd `posPart` KP flows)** (`Section 6.2`): under the
standard KP generator `kpGenerator L (2 * m) = posPart (L ^ (2 * m + 1))`, the time derivative of
`star L + dPow 1 * L * dPow (-1)` equals the commutator of the zero-order residue
`ofCoeff (D (constTerm (L ^ (2 * m + 1)))) * dPow (-1)` with `dPow 1 * L * dPow (-1)`. -/
theorem bType_odd_flow_remainder (dt : RingDerivation A)
    (hcomm : ∀ a : A, dt (D a) = D (dt a)) (hdt_star : ∀ a : A, dt (star a) = star (dt a))
    {L : PseudoDiffOp D} (hB : IsBTypeLax L) (m : ℕ)
    (hflow : liftDeriv dt hcomm L = kpGenerator L (2 * m) * L - L * kpGenerator L (2 * m)) :
    liftDeriv dt hcomm (star L + dPow 1 * L * dPow (-1)) =
      (ofCoeff (D (constTerm (L ^ (2 * m + 1)))) * dPow (-1)) * (dPow 1 * L * dPow (-1)) -
        (dPow 1 * L * dPow (-1)) * (ofCoeff (D (constTerm (L ^ (2 * m + 1)))) * dPow (-1)) := by
  rw [bType_residual_deriv_of_laxFlow dt hcomm hdt_star hB hflow,
    star_kpGenerator_odd_of_isBTypeLax hB m]
  congr 1 <;> congr 1 <;> abel

/-- Corollary of `bType_odd_flow_remainder`: when `D (constTerm (L ^ (2 * m + 1))) = 0`, the odd
`posPart` KP flow preserves the B-type constraint `star L + dPow 1 * L * dPow (-1) = 0`. -/
theorem bType_preserved_of_odd_flow_of_constTerm (dt : RingDerivation A)
    (hcomm : ∀ a : A, dt (D a) = D (dt a)) (hdt_star : ∀ a : A, dt (star a) = star (dt a))
    {L : PseudoDiffOp D} (hB : IsBTypeLax L) (m : ℕ)
    (hconst : D (constTerm (L ^ (2 * m + 1))) = 0)
    (hflow : liftDeriv dt hcomm L = kpGenerator L (2 * m) * L - L * kpGenerator L (2 * m)) :
    liftDeriv dt hcomm (star L + dPow 1 * L * dPow (-1)) = 0 := by
  rw [bType_odd_flow_remainder dt hcomm hdt_star hB m hflow, hconst]
  simp

/-- Any `★`-ring automorphism `α : A ≃+* A` commuting with `D` preserves `IsBTypeLax`. -/
theorem isBTypeLax_mapRingEquiv (α : A ≃+* A) (hD : ∀ a : A, α (D a) = D (α a))
    (hα_star : ∀ a : A, α (star a) = star (α a)) (L : PseudoDiffOp D) :
    IsBTypeLax (PseudoDiffOp.mapRingEquiv α hD L) ↔ IsBTypeLax L := by
  let e := PseudoDiffOp.mapRingEquiv α hD
  have h1 : e (dPow (D := D) 1) = dPow 1 := PseudoDiffOp.mapRingEquiv_dPow α hD 1
  have hm1 : e (dPow (D := D) (-1)) = dPow (-1) := PseudoDiffOp.mapRingEquiv_dPow α hD (-1)
  have hlhs : e (star L) = star (e L) := mapRingEquiv_star α hD hα_star L
  have hrhs : e (-(dPow 1 * L * dPow (-1))) = -(dPow 1 * e L * dPow (-1)) := by
    simp only [map_neg, map_mul, h1, hm1]
  rw [isBTypeLax_def, isBTypeLax_def, ← hlhs, ← hrhs]
  exact e.injective.eq_iff

end BTypeReduction

end Papers.arxiv_2601_17105
