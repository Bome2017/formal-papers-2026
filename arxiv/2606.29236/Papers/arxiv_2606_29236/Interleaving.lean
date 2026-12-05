module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Ta, Van Khu Vu, "Near-Optimal
   Covering Sequences", arXiv:2606.29236, https://arxiv.org/abs/2606.29236. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29236.RadiusOneCSC
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Order.PiLex

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Nat.Sqrt

/-!
# Section 3 (Part 1): Interleaving Radius-One Covering Sequence Codes

This module formalizes the diagonal interleaving construction of Section 3 (`sec:interleaving`)
of Hoang Ta and Van Khu Vu, *Near-Optimal Covering Sequences* (`arXiv:2606.29236`), including
residue-class spans (`eq:mi-definition`), the diagonal phase action (`eq:diagonal-action`) and its
orbits, the interleaved family $\mathcal{P}_n$ (`eq:interleaved-word`), Proposition 3.1
(`prop:interleaving-cover`), and Proposition 3.2 (`prop:interleaving-size`).

## Main declarations

* `residueSpan`, `sum_residueSpan`, `residueSpan_ge`, `div_le_residueSpan`,
  `residueSpan_le_div_add_one` (`eq:mi-definition`).
* `productLength`, `productLength_def` ($P = \prod_{i=0}^{R-1} Q(\mathcal{F}_{m_i})$).
* `ComponentTuple`, `tupleLen`, `diagOrder`, `PhaseSpace`, `diagShift`, `DiagOrbit`, `orbitRep`.
* `InterleavedIndex`, `interleavedCSC` ($\mathcal{P}_n$, `eq:interleaved-word`).
* `isIndexedCSC_interleavedCSC` (Proposition 3.1, `prop:interleaving-cover`).
* `totalCyclicLength_interleavedCSC`, `numComponents_interleavedCSC_exact`,
  `numComponents_interleavedCSC_le`, `numComponents_interleavedCSC_asymptotic`
  (Proposition 3.2, `prop:interleaving-size`).
-/

public section

namespace Papers.arxiv_2606_29236

open Filter Finset Function InformationTheory

/-! ### Residue-class spans (`eq:mi-definition`) and product length -/

section ResidueSpans

/-- The span $m_i$ of residue class $i \pmod R$ in a length-$n$ word (`eq:mi-definition`):
$m_i = \lfloor n / R \rfloor + 1$ for $0 \le i < n \bmod R$ and $m_i = \lfloor n / R \rfloor$
otherwise. -/
def residueSpan (R n : ℕ) (i : Fin R) : ℕ :=
  if i.1 < n % R then n / R + 1 else n / R

/-- Definitional unfolding of `residueSpan`. -/
theorem residueSpan_def (R n : ℕ) (i : Fin R) :
    residueSpan R n i = if i.1 < n % R then n / R + 1 else n / R := by
  rfl

/-- Lower bound $\lfloor n / R \rfloor \le m_i$ for every residue class $i$. -/
theorem div_le_residueSpan (R n : ℕ) (i : Fin R) : n / R ≤ residueSpan R n i := by
  rw [residueSpan_def]
  split_ifs <;> omega

/-- Upper bound $m_i \le \lfloor n / R \rfloor + 1$ for every residue class $i$. -/
theorem residueSpan_le_div_add_one (R n : ℕ) (i : Fin R) : residueSpan R n i ≤ n / R + 1 := by
  rw [residueSpan_def]
  split_ifs <;> omega

/-- If $R (q + 1) \le n$, then every residue-class span satisfies $q + 1 \le m_i$. -/
theorem residueSpan_ge {q R n : ℕ} (hn : R * (q + 1) ≤ n) (i : Fin R) :
    q + 1 ≤ residueSpan R n i := by
  have hRpos : 0 < R := Nat.zero_lt_of_lt i.2
  have hdiv : q + 1 ≤ n / R := by
    rw [Nat.le_div_iff_mul_le hRpos]
    linarith
  exact hdiv.trans (div_le_residueSpan R n i)

/-- The residue-class spans partition $n$: $\sum_{i=0}^{R-1} m_i = n$ (`eq:mi-definition`). -/
theorem sum_residueSpan {R : ℕ} (hR : 1 ≤ R) (n : ℕ) :
    ∑ i : Fin R, residueSpan R n i = n := by
  have hsplit : ∀ i : Fin R,
      residueSpan R n i = n / R + if i.1 < n % R then 1 else 0 := by
    intro i
    rw [residueSpan_def]
    split_ifs <;> omega
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Finset.sum_boole, Nat.cast_id]
  have hcard : (Finset.univ.filter fun i : Fin R ↦ i.1 < n % R).card =
      (Finset.univ : Finset (Fin (n % R))).card := by
    have hmod_lt : n % R < R := Nat.mod_lt n (by omega)
    refine Finset.card_bij
      (fun (i : Fin R) hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin (n % R)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ _ i₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨⟨j.1, lt_trans j.2 hmod_lt⟩, by simp [j.2], Fin.ext rfl⟩)
  rw [hcard, Finset.card_univ, Fintype.card_fin, Nat.div_add_mod]

/-- The product length $P = \prod_{i=0}^{R-1} Q(\mathcal{F}_{m_i})$. -/
noncomputable def productLength (q R n : ℕ) [NeZero q] (hq : 2 ≤ q) (hn : R * (q + 1) ≤ n) : ℕ :=
  ∏ i : Fin R, totalCyclicLength (radiusOneCSC q (residueSpan R n i) hq (residueSpan_ge hn i))

/-- Definitional unfolding of `productLength`. -/
theorem productLength_def (q R n : ℕ) [NeZero q] (hq : 2 ≤ q) (hn : R * (q + 1) ≤ n) :
    productLength q R n hq hn =
      ∏ i : Fin R,
        totalCyclicLength (radiusOneCSC q (residueSpan R n i) hq (residueSpan_ge hn i)) := by
  rfl

end ResidueSpans

/-! ### Component tuples, phase spaces, diagonal action, and diagonal orbits -/

section DiagonalOrbits

/-- The product type $\mathcal{F}_0 \times \cdots \times \mathcal{F}_{R-1}$ of component-cycle
tuples $\mathbf{A} = (A_0, \ldots, A_{R-1})$. -/
abbrev ComponentTuple (q R n : ℕ) (hq : 2 ≤ q) (hn : R * (q + 1) ≤ n) : Type :=
  ∀ i : Fin R, StateCycle q (residueSpan R n i) hq (residueSpan_ge hn i)

/-- The length $\ell_i = \mathrm{len}(A_i)$ of the $i$-th component in a tuple $\mathbf{A}$. -/
noncomputable def tupleLen (q R n : ℕ) [NeZero q] (hq : 2 ≤ q) (hn : R * (q + 1) ≤ n)
    (A : ComponentTuple q R n hq hn) (i : Fin R) : ℕ :=
  (radiusOneCSC q (residueSpan R n i) hq (residueSpan_ge hn i) (A i)).length

/-- Definitional unfolding of `tupleLen`. -/
theorem tupleLen_def (q R n : ℕ) [NeZero q] (hq : 2 ≤ q) (hn : R * (q + 1) ≤ n)
    (A : ComponentTuple q R n hq hn) (i : Fin R) :
    tupleLen q R n hq hn A i =
      (radiusOneCSC q (residueSpan R n i) hq (residueSpan_ge hn i) (A i)).length := by
  rfl

/-- Every component length in a tuple is strictly positive. -/
theorem tupleLen_pos (q R n : ℕ) [NeZero q] (hq : 2 ≤ q) (hn : R * (q + 1) ≤ n)
    (A : ComponentTuple q R n hq hn) (i : Fin R) :
    0 < tupleLen q R n hq hn A i := by
  rw [tupleLen_def, length_radiusOneCSC]
  exact cycleLen_pos (A i)

/-- Every component length in a tuple is nonzero. -/
instance instNeZeroTupleLen (q R n : ℕ) [NeZero q] (hq : 2 ≤ q) (hn : R * (q + 1) ≤ n)
    (A : ComponentTuple q R n hq hn) (i : Fin R) :
    NeZero (tupleLen q R n hq hn A i) :=
  ⟨(tupleLen_pos q R n hq hn A i).ne'⟩

/-- The diagonal order $L = \mathrm{lcm}(\ell_0, \ldots, \ell_{R-1})$ (`eq:L-lcm`). -/
noncomputable def diagOrder (q R n : ℕ) [NeZero q] (hq : 2 ≤ q) (hn : R * (q + 1) ≤ n)
    (A : ComponentTuple q R n hq hn) : ℕ :=
  Finset.univ.lcm (tupleLen q R n hq hn A)

/-- Definitional unfolding of `diagOrder`. -/
theorem diagOrder_def (q R n : ℕ) [NeZero q] (hq : 2 ≤ q) (hn : R * (q + 1) ≤ n)
    (A : ComponentTuple q R n hq hn) :
    diagOrder q R n hq hn A = Finset.univ.lcm (tupleLen q R n hq hn A) := by
  rfl

private lemma finset_lcm_pos {R : ℕ} (ℓ : Fin R → ℕ) [∀ i, NeZero (ℓ i)] :
    0 < Finset.univ.lcm ℓ := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  rw [Finset.lcm_eq_zero_iff] at h0
  obtain ⟨i, _, hi⟩ := h0
  exact NeZero.ne (ℓ i) hi

/-- The diagonal order $L$ is strictly positive. -/
theorem diagOrder_pos (q R n : ℕ) [NeZero q] (hq : 2 ≤ q) (hn : R * (q + 1) ≤ n)
    (A : ComponentTuple q R n hq hn) :
    0 < diagOrder q R n hq hn A := by
  rw [diagOrder_def]
  exact finset_lcm_pos (tupleLen q R n hq hn A)

/-- Each component length $\ell_i$ divides the diagonal order $L$. -/
theorem tupleLen_dvd_diagOrder (q R n : ℕ) [NeZero q] (hq : 2 ≤ q) (hn : R * (q + 1) ≤ n)
    (A : ComponentTuple q R n hq hn) (i : Fin R) :
    tupleLen q R n hq hn A i ∣ diagOrder q R n hq hn A := by
  rw [diagOrder_def]
  exact Finset.dvd_lcm (Finset.mem_univ i)

/-- The diagonal order $L$ divides the product $\prod_{i=0}^{R-1} \ell_i$. -/
theorem diagOrder_dvd_prod_tupleLen (q R n : ℕ) [NeZero q] (hq : 2 ≤ q) (hn : R * (q + 1) ≤ n)
    (A : ComponentTuple q R n hq hn) :
    diagOrder q R n hq hn A ∣ ∏ i : Fin R, tupleLen q R n hq hn A i := by
  rw [diagOrder_def]
  exact Finset.lcm_dvd fun i _ ↦ Finset.dvd_prod_of_mem (tupleLen q R n hq hn A) (Finset.mem_univ i)

/-- The product phase space $G_{\mathbf{A}} = \mathbb{Z}_{\ell_0} \times \cdots \times
\mathbb{Z}_{\ell_{R-1}}$. -/
abbrev PhaseSpace {R : ℕ} (ℓ : Fin R → ℕ) : Type :=
  ∀ i : Fin R, ZMod (ℓ i)

/-- The diagonal translation $\tau(\alpha_0, \ldots, \alpha_{R-1}) = (\alpha_0 + 1, \ldots,
\alpha_{R-1} + 1)$ (`eq:diagonal-action`). -/
def diagShift {R : ℕ} {ℓ : Fin R → ℕ} (α : PhaseSpace ℓ) : PhaseSpace ℓ :=
  fun i ↦ α i + 1

/-- Coordinate evaluation of `diagShift`. -/
@[simp]
theorem diagShift_apply {R : ℕ} {ℓ : Fin R → ℕ} (α : PhaseSpace ℓ) (i : Fin R) :
    diagShift α i = α i + 1 := by
  rfl

/-- Iterating the diagonal shift `t` times adds `t` in every coordinate. -/
theorem diagShift_iterate_apply {R : ℕ} {ℓ : Fin R → ℕ} (t : ℕ) (α : PhaseSpace ℓ) (i : Fin R) :
    (diagShift^[t] α) i = α i + (t : ZMod (ℓ i)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', diagShift_apply, ih, Nat.cast_succ, add_assoc]

/-- Two phase vectors lie in the same diagonal orbit if one is an integer diagonal translate of
the other. -/
def diagSetoid {R : ℕ} (ℓ : Fin R → ℕ) : Setoid (PhaseSpace ℓ) where
  r α β := ∃ t : ℤ, ∀ i : Fin R, α i + (t : ZMod (ℓ i)) = β i
  iseqv :=
    ⟨fun α ↦ ⟨0, fun i ↦ by simp⟩,
     fun ⟨t, ht⟩ ↦ ⟨-t, fun i ↦ by rw [← ht i, Int.cast_neg, add_neg_cancel_right]⟩,
     fun ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ ↦ ⟨t₁ + t₂, fun i ↦ by
       rw [Int.cast_add, ← add_assoc, ht₁ i, ht₂ i]⟩⟩

/-- The type of diagonal orbits in the phase space $G_{\mathbf{A}}$. -/
abbrev DiagOrbit {R : ℕ} (ℓ : Fin R → ℕ) : Type :=
  Quotient (diagSetoid ℓ)

/-- `DiagOrbit ℓ` is finite whenever all moduli `ℓ i` are nonzero. -/
noncomputable instance instFintypeDiagOrbit {R : ℕ} (ℓ : Fin R → ℕ) [∀ i, NeZero (ℓ i)] :
    Fintype (DiagOrbit ℓ) := by
  classical
  exact Quotient.fintype (diagSetoid ℓ)

/-- Decidable equality on `DiagOrbit ℓ`. -/
noncomputable instance instDecidableEqDiagOrbit {R : ℕ} (ℓ : Fin R → ℕ) :
    DecidableEq (DiagOrbit ℓ) :=
  Classical.decEq _

private lemma diagSetoid_iff_exists_fin_lcm {R : ℕ} {ℓ : Fin R → ℕ} [∀ i, NeZero (ℓ i)]
    (α β : PhaseSpace ℓ) :
    (diagSetoid ℓ).r α β ↔
      ∃ t : Fin (Finset.univ.lcm ℓ), diagShift^[t.1] α = β := by
  set L := Finset.univ.lcm ℓ
  have hLpos : 0 < L := finset_lcm_pos ℓ
  constructor
  · rintro ⟨z, hz⟩
    have hrem_nonneg : 0 ≤ z % (L : ℤ) := Int.emod_nonneg z (by omega)
    have hrem_lt : (z % (L : ℤ)).toNat < L := by
      have h1 : z % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos z (by omega)
      omega
    refine ⟨⟨(z % (L : ℤ)).toNat, hrem_lt⟩, funext fun i ↦ ?_⟩
    rw [diagShift_iterate_apply]
    have hdvd : ℓ i ∣ L := Finset.dvd_lcm (Finset.mem_univ i)
    have hLzero : (L : ZMod (ℓ i)) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact hdvd
    have hcast : (((z % (L : ℤ)).toNat : ℕ) : ZMod (ℓ i)) = (z : ZMod (ℓ i)) := by
      have hdiv : z = (L : ℤ) * (z / (L : ℤ)) + z % (L : ℤ) := (Int.mul_ediv_add_emod z L).symm
      have htoNat : ((z % (L : ℤ)).toNat : ℤ) = z % (L : ℤ) := Int.toNat_of_nonneg hrem_nonneg
      calc (((z % (L : ℤ)).toNat : ℕ) : ZMod (ℓ i))
          = (((z % (L : ℤ)).toNat : ℤ) : ZMod (ℓ i)) := by norm_cast
        _ = (z % (L : ℤ) : ZMod (ℓ i)) := by rw [htoNat]
        _ = ((((L : ℤ) * (z / (L : ℤ)) + z % (L : ℤ)) : ℤ) : ZMod (ℓ i)) := by
            push_cast
            rw [hLzero, zero_mul, zero_add]
        _ = (z : ZMod (ℓ i)) := by rw [← hdiv]
    rw [hcast, hz i]
  · rintro ⟨t, rfl⟩
    exact ⟨(t.1 : ℤ), fun i ↦ by rw [Int.cast_natCast, diagShift_iterate_apply]⟩

private lemma diagShift_iterate_inj {R : ℕ} {ℓ : Fin R → ℕ}
    (α : PhaseSpace ℓ) {t₁ t₂ : Fin (Finset.univ.lcm ℓ)}
    (heq : diagShift^[t₁.1] α = diagShift^[t₂.1] α) : t₁ = t₂ := by
  by_contra hne
  wlog hlt : t₁.1 < t₂.1 generalizing t₁ t₂
  · exact this heq.symm (Ne.symm hne) (by omega)
  have hdvd_all : ∀ i : Fin R, ℓ i ∣ (t₂.1 - t₁.1) := by
    intro i
    have hi := congrFun heq i
    rw [diagShift_iterate_apply, diagShift_iterate_apply] at hi
    have hcancel : (t₁.1 : ZMod (ℓ i)) = (t₂.1 : ZMod (ℓ i)) := add_left_cancel hi
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hlt.le, sub_eq_zero]
    exact hcancel.symm
  have hdvd_lcm : Finset.univ.lcm ℓ ∣ (t₂.1 - t₁.1) :=
    Finset.lcm_dvd fun i _ ↦ hdvd_all i
  have hle : Finset.univ.lcm ℓ ≤ t₂.1 - t₁.1 := Nat.le_of_dvd (by omega) hdvd_lcm
  omega

/-- The finset of phase vectors belonging to a diagonal orbit `D`. -/
noncomputable def orbitFinset {R : ℕ} {ℓ : Fin R → ℕ} [∀ i, NeZero (ℓ i)]
    (D : DiagOrbit ℓ) : Finset (PhaseSpace ℓ) := by
  classical
  exact Finset.univ.filter fun α ↦ (Quotient.mk (diagSetoid ℓ) α : DiagOrbit ℓ) = D

/-- Membership in `orbitFinset D`. -/
theorem mem_orbitFinset_iff {R : ℕ} {ℓ : Fin R → ℕ} [∀ i, NeZero (ℓ i)]
    {D : DiagOrbit ℓ} {α : PhaseSpace ℓ} :
    α ∈ orbitFinset D ↔ (Quotient.mk (diagSetoid ℓ) α : DiagOrbit ℓ) = D := by
  classical
  simp [orbitFinset]

private lemma orbitFinset_nonempty {R : ℕ} {ℓ : Fin R → ℕ} [∀ i, NeZero (ℓ i)]
    (D : DiagOrbit ℓ) : (orbitFinset D).Nonempty :=
  ⟨Quotient.out D, mem_orbitFinset_iff.mpr (Quotient.out_eq D)⟩

/-- Every diagonal orbit has cardinality equal to $L = \mathrm{lcm}(\ell_0, \ldots, \ell_{R-1})$. -/
theorem card_orbitFinset {R : ℕ} {ℓ : Fin R → ℕ} [∀ i, NeZero (ℓ i)] (D : DiagOrbit ℓ) :
    (orbitFinset D).card = Finset.univ.lcm ℓ := by
  set α := Quotient.out D
  have hα : (Quotient.mk (diagSetoid ℓ) α : DiagOrbit ℓ) = D := Quotient.out_eq D
  symm
  rw [← Finset.card_fin (Finset.univ.lcm ℓ)]
  refine Finset.card_bij (fun (t : Fin (Finset.univ.lcm ℓ)) _ ↦ diagShift^[t.1] α)
    (fun t _ ↦ ?_)
    (fun t₁ _ t₂ _ heq ↦ diagShift_iterate_inj α heq)
    (fun β hβ ↦ ?_)
  · rw [mem_orbitFinset_iff, ← hα]
    exact Quotient.sound ((diagSetoid ℓ).symm ((diagSetoid_iff_exists_fin_lcm α _).mpr ⟨t, rfl⟩))
  · have hq : (Quotient.mk (diagSetoid ℓ) α : DiagOrbit ℓ) =
        Quotient.mk (diagSetoid ℓ) β := hα.trans (mem_orbitFinset_iff.mp hβ).symm
    obtain ⟨t, ht⟩ := (diagSetoid_iff_exists_fin_lcm α β).mp (Quotient.exact hq)
    exact ⟨t, Finset.mem_univ t, ht⟩

/-- Product identity for the number of diagonal orbits:
$|\mathrm{DiagOrbit}(\ell)| \cdot \mathrm{lcm}(\ell) = \prod_{i=0}^{R-1} \ell_i$. -/
theorem card_diagOrbit_mul_lcm {R : ℕ} (ℓ : Fin R → ℕ) [∀ i, NeZero (ℓ i)] :
    Fintype.card (DiagOrbit ℓ) * Finset.univ.lcm ℓ = ∏ i : Fin R, ℓ i := by
  classical
  have hdisj : Set.PairwiseDisjoint
      ((Finset.univ : Finset (DiagOrbit ℓ)) : Set (DiagOrbit ℓ))
      (fun D ↦ orbitFinset D) := by
    intro D₁ _ D₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro α h1 h2
    exact hne ((mem_orbitFinset_iff.mp h1).symm.trans (mem_orbitFinset_iff.mp h2))
  have hunion : (Finset.univ : Finset (DiagOrbit ℓ)).biUnion orbitFinset = Finset.univ := by
    ext α
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_orbitFinset_iff, iff_true]
    exact ⟨Quotient.mk (diagSetoid ℓ) α, rfl⟩
  calc Fintype.card (DiagOrbit ℓ) * Finset.univ.lcm ℓ
      = ∑ D : DiagOrbit ℓ, (orbitFinset D).card := by
        simp_rw [card_orbitFinset]
        simp
    _ = ((Finset.univ : Finset (DiagOrbit ℓ)).biUnion orbitFinset).card :=
        (Finset.card_biUnion hdisj).symm
    _ = (Finset.univ : Finset (PhaseSpace ℓ)).card := by rw [hunion]
    _ = ∏ i : Fin R, ℓ i := by
        rw [Finset.card_univ, Fintype.card_pi]
        refine Finset.prod_congr rfl fun i _ ↦ ZMod.card (ℓ i)

/-- The exact number of diagonal orbits is $(\prod_{i=0}^{R-1} \ell_i) / \mathrm{lcm}(\ell)$. -/
theorem card_diagOrbit {R : ℕ} (ℓ : Fin R → ℕ) [∀ i, NeZero (ℓ i)] :
    Fintype.card (DiagOrbit ℓ) = (∏ i : Fin R, ℓ i) / Finset.univ.lcm ℓ := by
  have hLpos : 0 < Finset.univ.lcm ℓ := finset_lcm_pos ℓ
  rw [← card_diagOrbit_mul_lcm ℓ, Nat.mul_div_cancel _ hLpos]

private def phaseKey {R : ℕ} {ℓ : Fin R → ℕ} (α : PhaseSpace ℓ) : Lex (Fin R → ℕ) :=
  toLex fun i ↦ (α i).val

/-- The lexicographically least phase representative of a diagonal orbit `D`. -/
noncomputable def orbitRep {R : ℕ} {ℓ : Fin R → ℕ} [∀ i, NeZero (ℓ i)]
    (D : DiagOrbit ℓ) : PhaseSpace ℓ := by
  classical
  have hne : ((orbitFinset D).image phaseKey).Nonempty := (orbitFinset_nonempty D).image phaseKey
  have hmem := Finset.min'_mem ((orbitFinset D).image phaseKey) hne
  exact (Finset.mem_image.mp hmem).choose

/-- The chosen representative `orbitRep D` belongs to the orbit `D`. -/
theorem mk_orbitRep {R : ℕ} {ℓ : Fin R → ℕ} [∀ i, NeZero (ℓ i)] (D : DiagOrbit ℓ) :
    (Quotient.mk (diagSetoid ℓ) (orbitRep D) : DiagOrbit ℓ) = D := by
  classical
  have hne : ((orbitFinset D).image phaseKey).Nonempty := (orbitFinset_nonempty D).image phaseKey
  have hmem := Finset.min'_mem ((orbitFinset D).image phaseKey) hne
  exact mem_orbitFinset_iff.mp (Finset.mem_image.mp hmem).choose_spec.1

/-- `orbitRep D` is lexicographically least among all phase vectors in the orbit `D`. -/
theorem orbitRep_le {R : ℕ} {ℓ : Fin R → ℕ} [∀ i, NeZero (ℓ i)] (D : DiagOrbit ℓ)
    {α : PhaseSpace ℓ} (hα : (Quotient.mk (diagSetoid ℓ) α : DiagOrbit ℓ) = D) :
    toLex (fun i ↦ (orbitRep D i).val) ≤ toLex (fun i ↦ (α i).val) := by
  classical
  have hne : ((orbitFinset D).image phaseKey).Nonempty := (orbitFinset_nonempty D).image phaseKey
  have hmem := Finset.min'_mem ((orbitFinset D).image phaseKey) hne
  have hspec := (Finset.mem_image.mp hmem).choose_spec
  change phaseKey (orbitRep D) ≤ phaseKey α
  have hkey : phaseKey (orbitRep D) = ((orbitFinset D).image phaseKey).min' hne := hspec.2
  rw [hkey]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨α, mem_orbitFinset_iff.mpr hα, rfl⟩)

/-- Every phase vector `β` in orbit `D` is obtained by shifting `orbitRep D` diagonally by some
`t < Finset.univ.lcm ℓ`. -/
theorem exists_shift_orbitRep {R : ℕ} {ℓ : Fin R → ℕ} [∀ i, NeZero (ℓ i)]
    (β : PhaseSpace ℓ) :
    ∃ t : Fin (Finset.univ.lcm ℓ),
      diagShift^[t.1] (orbitRep (Quotient.mk (diagSetoid ℓ) β)) = β := by
  have hq : (Quotient.mk (diagSetoid ℓ)
      (orbitRep (Quotient.mk (diagSetoid ℓ) β)) : DiagOrbit ℓ) =
      Quotient.mk (diagSetoid ℓ) β := mk_orbitRep _
  exact (diagSetoid_iff_exists_fin_lcm _ β).mp (Quotient.exact hq)

end DiagonalOrbits

/-! ### Interleaved family $\mathcal{P}_n$ (`eq:interleaved-word`) and Proposition 3.1 -/

section InterleavedFamily

/-- The index set of the interleaved covering sequence code $\mathcal{P}_n$: pairs
$(\mathbf{A}, \mathcal{D})$ of a component tuple and a diagonal orbit in $G_{\mathbf{A}}$. -/
abbrev InterleavedIndex (q R n : ℕ) [NeZero q] (hq : 2 ≤ q) (hn : R * (q + 1) ≤ n) : Type :=
  Σ A : ComponentTuple q R n hq hn, DiagOrbit (tupleLen q R n hq hn A)

/-- The interleaved cyclic sequence family $\mathcal{P}_n = \{W_{\mathbf{A}, \mathcal{D}}\}$
(`eq:interleaved-word`), where $W_{\mathbf{A}, \mathcal{D}}$ has length $R L$ and satisfies
$W_{\mathbf{A}, \mathcal{D}}[R t + i] = A_i[\alpha_i + t]$. -/
noncomputable def interleavedCSC (q R n : ℕ) [NeZero q] (hq : 2 ≤ q) (hR : 1 ≤ R)
    (hn : R * (q + 1) ≤ n) : InterleavedIndex q R n hq hn → List (ZMod q) :=
  fun ⟨A, D⟩ ↦
    let α := orbitRep D
    List.ofFn fun p : Fin (R * diagOrder q R n hq hn A) ↦
      let i : Fin R := ⟨p.1 % R, Nat.mod_lt p.1 (by omega)⟩
      (radiusOneCSC q (residueSpan R n i) hq (residueSpan_ge hn i) (A i))[
        ((α i).val + p.1 / R) % tupleLen q R n hq hn A i]'(by
          rw [← tupleLen_def]
          exact Nat.mod_lt _ (tupleLen_pos q R n hq hn A i))

/-- The length of each interleaved component $W_{\mathbf{A}, \mathcal{D}}$ equals $R L$. -/
@[simp]
theorem length_interleavedCSC (q R n : ℕ) [NeZero q] (hq : 2 ≤ q) (hR : 1 ≤ R)
    (hn : R * (q + 1) ≤ n) (x : InterleavedIndex q R n hq hn) :
    (interleavedCSC q R n hq hR hn x).length = R * diagOrder q R n hq hn x.1 := by
  rcases x with ⟨A, D⟩
  simp [interleavedCSC]

/-- Every member of the interleaved family $\mathcal{P}_n$ is nonempty. -/
theorem interleavedCSC_ne_nil (q R n : ℕ) [NeZero q] (hq : 2 ≤ q) (hR : 1 ≤ R)
    (hn : R * (q + 1) ≤ n) (x : InterleavedIndex q R n hq hn) :
    interleavedCSC q R n hq hR hn x ≠ [] := by
  apply List.ne_nil_of_length_pos
  rw [length_interleavedCSC]
  exact Nat.mul_pos (by omega) (diagOrder_pos q R n hq hn x.1)

/-- Cyclic round-indexing formula (`eq:interleaved-word`): for every $t \in \mathbb{N}$ and
$i \in \mathrm{Fin}\, R$,
$W_{\mathbf{A}, \mathcal{D}}[(R t + i) \bmod (R L)] = A_i[(\alpha_i + t) \bmod \ell_i]$. -/
theorem interleavedCSC_round_getElem (q R n : ℕ) [NeZero q] (hq : 2 ≤ q) (hR : 1 ≤ R)
    (hn : R * (q + 1) ≤ n) (A : ComponentTuple q R n hq hn)
    (D : DiagOrbit (tupleLen q R n hq hn A)) (t : ℕ) (i : Fin R) :
    (interleavedCSC q R n hq hR hn ⟨A, D⟩)[
        (R * t + i.1) % (interleavedCSC q R n hq hR hn ⟨A, D⟩).length]'(
      Nat.mod_lt _ (List.length_pos_of_ne_nil (interleavedCSC_ne_nil q R n hq hR hn ⟨A, D⟩))) =
      (radiusOneCSC q (residueSpan R n i) hq (residueSpan_ge hn i) (A i))[
        ((orbitRep D i).val + t) % tupleLen q R n hq hn A i]'(by
          rw [← tupleLen_def]
          exact Nat.mod_lt _ (tupleLen_pos q R n hq hn A i)) := by
  set L := diagOrder q R n hq hn A
  have hLpos : 0 < L := diagOrder_pos q R n hq hn A
  have hRpos : 0 < R := by omega
  have hlt : R * (t % L) + i.1 < R * L := by
    have h1 : t % L + 1 ≤ L := Nat.mod_lt t hLpos
    calc R * (t % L) + i.1
        < R * (t % L) + R := Nat.add_lt_add_left i.2 _
      _ = R * (t % L + 1) := by ring
      _ ≤ R * L := Nat.mul_le_mul_left R h1
  have hmod_RL : (R * t + i.1) % (R * L) = R * (t % L) + i.1 := by
    have ht : t = L * (t / L) + t % L := (Nat.div_add_mod t L).symm
    have hrew : R * t + i.1 = R * (t % L) + i.1 + R * L * (t / L) := by
      conv_lhs => rw [ht]
      ring
    rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hmod_R : (R * (t % L) + i.1) % R = i.1 := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
  have hdiv_R : (R * (t % L) + i.1) / R = t % L := by
    rw [Nat.mul_add_div hRpos, Nat.div_eq_of_lt i.2, add_zero]
  have hlen : (interleavedCSC q R n hq hR hn ⟨A, D⟩).length = R * L :=
    length_interleavedCSC q R n hq hR hn ⟨A, D⟩
  have hget :
      (interleavedCSC q R n hq hR hn ⟨A, D⟩)[
          (R * t + i.1) % (interleavedCSC q R n hq hR hn ⟨A, D⟩).length]'(
        Nat.mod_lt _ (List.length_pos_of_ne_nil (interleavedCSC_ne_nil q R n hq hR hn ⟨A, D⟩))) =
      (radiusOneCSC q (residueSpan R n i) hq (residueSpan_ge hn i) (A i))[
          ((orbitRep D i).val + t % L) % tupleLen q R n hq hn A i]'(by
            rw [← tupleLen_def]
            exact Nat.mod_lt _ (tupleLen_pos q R n hq hn A i)) := by
    have hidx : (R * t + i.1) % (interleavedCSC q R n hq hR hn ⟨A, D⟩).length =
        R * (t % L) + i.1 := by
      rw [hlen, hmod_RL]
    have h1 :
        (interleavedCSC q R n hq hR hn ⟨A, D⟩)[
            (R * t + i.1) % (interleavedCSC q R n hq hR hn ⟨A, D⟩).length]'(
          Nat.mod_lt _ (List.length_pos_of_ne_nil (interleavedCSC_ne_nil q R n hq hR hn ⟨A, D⟩))) =
        (interleavedCSC q R n hq hR hn ⟨A, D⟩)[R * (t % L) + i.1]'(by rw [hlen]; exact hlt) := by
      congr 1
    rw [h1]
    simp only [interleavedCSC, List.getElem_ofFn, hdiv_R]
    let f : Fin R → ZMod q := fun j ↦
      (radiusOneCSC q (residueSpan R n j) hq (residueSpan_ge hn j) (A j))[
        ((orbitRep D j).val + t % L) % tupleLen q R n hq hn A j]'(by
          rw [← tupleLen_def]
          exact Nat.mod_lt _ (tupleLen_pos q R n hq hn A j))
    exact congrArg f (Fin.ext hmod_R)
  rw [hget]
  congr 1
  have hdvd : tupleLen q R n hq hn A i ∣ L := tupleLen_dvd_diagOrder q R n hq hn A i
  rw [Nat.add_mod, Nat.mod_mod_of_dvd t hdvd, ← Nat.add_mod]

private def residueEquiv {R : ℕ} (hR : 1 ≤ R) (n : ℕ) :
    (Σ i : Fin R, Fin (residueSpan R n i)) ≃ Fin n where
  toFun p := ⟨p.1.1 + p.2.1 * R, by
    have hdiv := Nat.div_add_mod n R
    have hspan : p.2.1 < if p.1.1 < n % R then n / R + 1 else n / R := p.2.2
    split_ifs at hspan with hlt
    · have : p.2.1 ≤ n / R := by omega
      have hmul : p.2.1 * R ≤ R * (n / R) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left R this
      omega
    · have h1 : p.2.1 + 1 ≤ n / R := by omega
      have hmul : (p.2.1 + 1) * R ≤ R * (n / R) := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_left R h1
      have hlt' : p.1.1 + p.2.1 * R < (p.2.1 + 1) * R := by
        have := p.1.2
        linarith
      omega⟩
  invFun k := ⟨⟨k.1 % R, Nat.mod_lt k.1 (by omega)⟩, ⟨k.1 / R, by
    rw [residueSpan_def]
    dsimp only
    have hkdiv := Nat.div_add_mod k.1 R
    have hndiv := Nat.div_add_mod n R
    have hklt := k.2
    split_ifs with hlt
    · have : k.1 / R ≤ n / R := Nat.div_le_div_right hklt.le
      omega
    · by_contra hge
      push Not at hge
      have hmul : R * (n / R) ≤ R * (k.1 / R) := Nat.mul_le_mul_left R hge
      omega⟩⟩
  left_inv p := by
    rcases p with ⟨i, j⟩
    have hRpos : 0 < R := by omega
    have h1 : (i.1 + j.1 * R) % R = i.1 := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
    have h2 : (i.1 + j.1 * R) / R = j.1 := by
      rw [Nat.add_mul_div_right _ _ hRpos, Nat.div_eq_of_lt i.2, zero_add]
    have hi : (⟨(i.1 + j.1 * R) % R, Nat.mod_lt _ hRpos⟩ : Fin R) = i := Fin.ext h1
    refine Sigma.ext hi ?_
    exact (Fin.heq_ext_iff (congrArg (residueSpan R n) hi)).mpr h2
  right_inv k := by
    apply Fin.ext
    dsimp only
    rw [Nat.mul_comm, add_comm]
    exact Nat.div_add_mod k.1 R

/-- Proposition 3.1 (`prop:interleaving-cover`): the interleaved family $\mathcal{P}_n$ is an
$(n, R)$-covering sequence code. -/
theorem isIndexedCSC_interleavedCSC (q R n : ℕ) [NeZero q] (hq : 2 ≤ q) (hR : 1 ≤ R)
    (hn : R * (q + 1) ≤ n) :
    IsIndexedCSC (interleavedCSC q R n hq hR hn) n R := by
  rw [isIndexedCSC_def]
  refine ⟨interleavedCSC_ne_nil q R n hq hR hn, fun y ↦ ?_⟩
  let e := residueEquiv hR n
  let ySub : ∀ i : Fin R, Fin (residueSpan R n i) → ZMod q :=
    fun i j ↦ y (e ⟨i, j⟩)
  have hcov : ∀ i : Fin R, ∃ (γ : StateCycle q (residueSpan R n i) hq (residueSpan_ge hn i))
      (β : Fin (radiusOneCSC q (residueSpan R n i) hq (residueSpan_ge hn i) γ).length),
      hammingDist (ySub i)
        (InformationTheory.cyclicTuple
          (radiusOneCSC q (residueSpan R n i) hq (residueSpan_ge hn i) γ)
          (residueSpan R n i) β) ≤ 1 := by
    intro i
    obtain ⟨γ, w, hw, hd⟩ := ((isIndexedCSC_def _ _ _).mp
      (isIndexedCSC_radiusOneCSC q (residueSpan R n i) hq (residueSpan_ge hn i))).2 (ySub i)
    obtain ⟨β, rfl⟩ := InformationTheory.mem_cyclicTuples.mp hw
    exact ⟨γ, β, hd⟩
  let A : ComponentTuple q R n hq hn := fun i ↦ (hcov i).choose
  let βIdx : ∀ i : Fin R, Fin (tupleLen q R n hq hn A i) := fun i ↦
    ⟨((hcov i).choose_spec.choose).1, ((hcov i).choose_spec.choose).2⟩
  have hdist_i : ∀ i : Fin R,
      hammingDist (ySub i)
        (InformationTheory.cyclicTuple
          (radiusOneCSC q (residueSpan R n i) hq (residueSpan_ge hn i) (A i))
          (residueSpan R n i)
          ⟨(βIdx i).1, (βIdx i).2⟩) ≤ 1 :=
    fun i ↦ (hcov i).choose_spec.choose_spec
  let β : PhaseSpace (tupleLen q R n hq hn A) :=
    fun i ↦ ((βIdx i).1 : ZMod (tupleLen q R n hq hn A i))
  let D : DiagOrbit (tupleLen q R n hq hn A) := Quotient.mk (diagSetoid _) β
  obtain ⟨t, ht⟩ := exists_shift_orbitRep β
  have hRpos : 0 < R := by omega
  have hstart_lt : R * t.1 < (interleavedCSC q R n hq hR hn ⟨A, D⟩).length := by
    rw [length_interleavedCSC]
    exact Nat.mul_lt_mul_of_pos_left t.2 hRpos
  let start : Fin (interleavedCSC q R n hq hR hn ⟨A, D⟩).length := ⟨R * t.1, hstart_lt⟩
  let w : Fin n → ZMod q :=
    InformationTheory.cyclicTuple (interleavedCSC q R n hq hR hn ⟨A, D⟩) n start
  refine ⟨⟨A, D⟩, w, ⟨start, rfl⟩, ?_⟩
  have hphase_eq : ∀ i : Fin R,
      ((orbitRep D i).val + t.1) % tupleLen q R n hq hn A i = (βIdx i).1 := by
    intro i
    have hi := congrFun ht i
    rw [diagShift_iterate_apply] at hi
    have hval := congrArg ZMod.val hi
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod] at hval
    have hβval : (β i).val = (βIdx i).1 := by
      dsimp only [β]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (βIdx i).2]
    exact hval.trans hβval
  have hw_eq : ∀ (i : Fin R) (j : Fin (residueSpan R n i)),
      w (e ⟨i, j⟩) =
        InformationTheory.cyclicTuple
          (radiusOneCSC q (residueSpan R n i) hq (residueSpan_ge hn i) (A i))
          (residueSpan R n i) ⟨(βIdx i).1, (βIdx i).2⟩ j := by
    intro i j
    dsimp only [w]
    rw [InformationTheory.cyclicTuple_apply, InformationTheory.cyclicTuple_apply]
    have hidx : start.1 + (e ⟨i, j⟩).1 = R * (t.1 + j.1) + i.1 := by
      change R * t.1 + (i.1 + j.1 * R) = R * (t.1 + j.1) + i.1
      ring
    simp_rw [hidx]
    rw [interleavedCSC_round_getElem]
    congr 1
    rw [← tupleLen_def, ← add_assoc, Nat.add_mod, hphase_eq i, Nat.add_mod_mod]
  have hdist_sum :
      hammingDist y w =
        ∑ i : Fin R,
          hammingDist (ySub i)
            (InformationTheory.cyclicTuple
              (radiusOneCSC q (residueSpan R n i) hq (residueSpan_ge hn i) (A i))
              (residueSpan R n i) ⟨(βIdx i).1, (βIdx i).2⟩) := by
    rw [hammingDist]
    have hcard_e :
        (Finset.univ.filter fun k : Fin n ↦ y k ≠ w k).card =
          (Finset.univ.filter fun p : (Σ i : Fin R, Fin (residueSpan R n i)) ↦
            y (e p) ≠ w (e p)).card := by
      symm
      refine Finset.card_bij (fun p _ ↦ e p)
        (fun p hp ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp)
        (fun p₁ _ p₂ _ h ↦ e.injective h)
        (fun k hk ↦ ⟨e.symm k, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, e.apply_symm_apply] at hk ⊢
          exact hk, e.apply_symm_apply k⟩)
    rw [hcard_e]
    have hsigma :
        (Finset.univ.filter fun p : (Σ i : Fin R, Fin (residueSpan R n i)) ↦
          y (e p) ≠ w (e p)) =
        (Finset.univ : Finset (Fin R)).sigma fun i ↦
          Finset.univ.filter fun j : Fin (residueSpan R n i) ↦ y (e ⟨i, j⟩) ≠ w (e ⟨i, j⟩) := by
      ext ⟨i, j⟩
      simp
    rw [hsigma, Finset.card_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hammingDist]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ySub, hw_eq i j]
  rw [hdist_sum]
  calc ∑ i : Fin R,
          hammingDist (ySub i)
            (InformationTheory.cyclicTuple
              (radiusOneCSC q (residueSpan R n i) hq (residueSpan_ge hn i) (A i))
              (residueSpan R n i) ⟨(βIdx i).1, (βIdx i).2⟩)
      ≤ ∑ _i : Fin R, 1 := Finset.sum_le_sum fun i _ ↦ hdist_i i
    _ = R := by simp

end InterleavedFamily

/-! ### Proposition 3.2 (`prop:interleaving-size`): total length, component count, asymptotics -/

section SizeAndAsymptotics

/-- Proposition 3.2 (Part 1, `eq:product-total-length`):
$Q(\mathcal{P}_n) = R P$. -/
theorem totalCyclicLength_interleavedCSC (q R n : ℕ) [NeZero q] (hq : 2 ≤ q) (hR : 1 ≤ R)
    (hn : R * (q + 1) ≤ n) :
    totalCyclicLength (interleavedCSC q R n hq hR hn) = R * productLength q R n hq hn := by
  rw [totalCyclicLength_def, Fintype.sum_sigma]
  have hinner : ∀ A : ComponentTuple q R n hq hn,
      ∑ D : DiagOrbit (tupleLen q R n hq hn A),
        (interleavedCSC q R n hq hR hn ⟨A, D⟩).length =
      R * ∏ i : Fin R, tupleLen q R n hq hn A i := by
    intro A
    simp_rw [length_interleavedCSC, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← mul_assoc, mul_comm (Fintype.card _) R, mul_assoc, diagOrder_def,
      card_diagOrbit_mul_lcm (tupleLen q R n hq hn A)]
  simp_rw [hinner, ← Finset.mul_sum]
  congr 1
  rw [productLength_def]
  simp_rw [totalCyclicLength_def]
  rw [Fintype.prod_sum]
  rfl

/-- Proposition 3.2 (exact component count, `eq:D-product-exact`):
$D(\mathcal{P}_n) = \sum_{\mathbf{A}} \frac{\prod_{i=0}^{R-1} \ell_i}{\mathrm{lcm}(\ell_0, \ldots,
\ell_{R-1})}$. -/
theorem numComponents_interleavedCSC_exact (q R n : ℕ) [NeZero q] (hq : 2 ≤ q) (hR : 1 ≤ R)
    (hn : R * (q + 1) ≤ n) :
    numComponents (interleavedCSC q R n hq hR hn) =
      ∑ A : ComponentTuple q R n hq hn,
        (∏ i : Fin R, tupleLen q R n hq hn A i) / diagOrder q R n hq hn A := by
  rw [numComponents_def, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [diagOrder_def, card_diagOrbit (tupleLen q R n hq hn A)]

private lemma sum_piFinset_prod_eq {R : ℕ} {α : Fin R → Type*} [∀ i, Finite (α i)]
    (s : ∀ i : Fin R, Finset (α i)) (f : ∀ i : Fin R, α i → ℕ) :
    ∑ A ∈ Fintype.piFinset s, ∏ i : Fin R, f i (A i) =
      ∏ i : Fin R, ∑ a ∈ s i, f i a := by
  classical
  have : ∀ i, Fintype (α i) := fun i ↦ Fintype.ofFinite (α i)
  have h1 : ∀ i : Fin R,
      ∑ a ∈ s i, f i a = ∑ a : α i, if a ∈ s i then f i a else 0 := by
    intro i
    rw [← Finset.sum_filter]
    congr 1
    ext a
    simp
  simp_rw [h1]
  rw [Fintype.prod_sum]
  rw [← Finset.sum_subset (Finset.subset_univ (Fintype.piFinset s))]
  · refine Finset.sum_congr rfl fun A hA ↦ ?_
    rw [Fintype.mem_piFinset] at hA
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [hA i]
  · intro A _ hnot
    rw [Fintype.mem_piFinset] at hnot
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Proposition 3.2 (Part 2, `eq:product-component-bound`): for every integer $h \ge 1$,
$D(\mathcal{P}_n) \le \frac{P}{h} + \left(\frac{q^h}{q - 1}\right)^R$. -/
theorem numComponents_interleavedCSC_le (q R n : ℕ) [NeZero q] (hq : 2 ≤ q) (hR : 1 ≤ R)
    (hn : R * (q + 1) ≤ n) {h : ℕ} (hh : 1 ≤ h) :
    (numComponents (interleavedCSC q R n hq hR hn) : ℝ) ≤
      (productLength q R n hq hn : ℝ) / (h : ℝ) + ((q : ℝ) ^ h / ((q : ℝ) - 1)) ^ R := by
  classical
  rw [numComponents_interleavedCSC_exact q R n hq hR hn]
  let Sshort : Finset (ComponentTuple q R n hq hn) :=
    Finset.univ.filter fun A ↦ ∀ i : Fin R, tupleLen q R n hq hn A i < h
  let Slong : Finset (ComponentTuple q R n hq hn) :=
    Finset.univ.filter fun A ↦ ¬ ∀ i : Fin R, tupleLen q R n hq hn A i < h
  have hdisj : Disjoint Sshort Slong := by
    rw [Finset.disjoint_left]
    intro A h1 h2
    simp only [Sshort, Slong, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h2 h1
  have hunion : Sshort ∪ Slong = Finset.univ := by
    ext A
    simp only [Sshort, Slong, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact em _
  have hsplit :
      ∑ A : ComponentTuple q R n hq hn,
        (∏ i : Fin R, tupleLen q R n hq hn A i) / diagOrder q R n hq hn A =
      (∑ A ∈ Slong, (∏ i : Fin R, tupleLen q R n hq hn A i) / diagOrder q R n hq hn A) +
      (∑ A ∈ Sshort, (∏ i : Fin R, tupleLen q R n hq hn A i) / diagOrder q R n hq hn A) := by
    rw [← hunion, Finset.sum_union hdisj, add_comm]
  rw [hsplit, Nat.cast_add]
  have hlong_bound :
      ((∑ A ∈ Slong,
        (∏ i : Fin R, tupleLen q R n hq hn A i) / diagOrder q R n hq hn A : ℕ) : ℝ) ≤
      (productLength q R n hq hn : ℝ) / (h : ℝ) := by
    have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
    rw [le_div_iff₀ hh_pos]
    have hnat :
        (∑ A ∈ Slong, (∏ i : Fin R, tupleLen q R n hq hn A i) / diagOrder q R n hq hn A) * h ≤
        productLength q R n hq hn := by
      rw [Finset.sum_mul]
      calc ∑ A ∈ Slong,
              ((∏ i : Fin R, tupleLen q R n hq hn A i) / diagOrder q R n hq hn A) * h
          ≤ ∑ A ∈ Slong, ∏ i : Fin R, tupleLen q R n hq hn A i := by
            refine Finset.sum_le_sum fun A hA ↦ ?_
            simp only [Slong, Finset.mem_filter, Finset.mem_univ, true_and] at hA
            push Not at hA
            obtain ⟨i, hi⟩ := hA
            have hL_ge : h ≤ diagOrder q R n hq hn A :=
              hi.trans (Nat.le_of_dvd (diagOrder_pos q R n hq hn A)
                (tupleLen_dvd_diagOrder q R n hq hn A i))
            calc ((∏ j : Fin R, tupleLen q R n hq hn A j) / diagOrder q R n hq hn A) * h
                ≤ ((∏ j : Fin R, tupleLen q R n hq hn A j) / diagOrder q R n hq hn A) *
                    diagOrder q R n hq hn A := Nat.mul_le_mul_left _ hL_ge
              _ = ∏ j : Fin R, tupleLen q R n hq hn A j :=
                  Nat.div_mul_cancel (diagOrder_dvd_prod_tupleLen q R n hq hn A)
        _ ≤ ∑ A : ComponentTuple q R n hq hn, ∏ i : Fin R, tupleLen q R n hq hn A i :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ = productLength q R n hq hn := by
            rw [productLength_def]
            simp_rw [totalCyclicLength_def]
            rw [Fintype.prod_sum]
            rfl
    exact_mod_cast hnat
  have hshort_bound :
      ((∑ A ∈ Sshort,
        (∏ i : Fin R, tupleLen q R n hq hn A i) / diagOrder q R n hq hn A : ℕ) : ℝ) ≤
      ((q : ℝ) ^ h / ((q : ℝ) - 1)) ^ R := by
    let shortSet : ∀ i : Fin R,
        Finset (StateCycle q (residueSpan R n i) hq (residueSpan_ge hn i)) :=
      fun i ↦ Finset.univ.filter fun γ ↦
        (radiusOneCSC q (residueSpan R n i) hq (residueSpan_ge hn i) γ).length < h
    have hSshort_eq : Sshort = Fintype.piFinset shortSet := by
      ext A
      simp [Sshort, shortSet, tupleLen_def]
    have hnat :
        ∑ A ∈ Sshort, (∏ i : Fin R, tupleLen q R n hq hn A i) / diagOrder q R n hq hn A ≤
        ∏ i : Fin R, ∑ γ ∈ shortSet i,
          (radiusOneCSC q (residueSpan R n i) hq (residueSpan_ge hn i) γ).length := by
      calc ∑ A ∈ Sshort, (∏ i : Fin R, tupleLen q R n hq hn A i) / diagOrder q R n hq hn A
          ≤ ∑ A ∈ Sshort, ∏ i : Fin R, tupleLen q R n hq hn A i :=
            Finset.sum_le_sum fun A _ ↦ Nat.div_le_self _ _
        _ = ∏ i : Fin R, ∑ γ ∈ shortSet i,
              (radiusOneCSC q (residueSpan R n i) hq (residueSpan_ge hn i) γ).length := by
            rw [hSshort_eq]
            exact sum_piFinset_prod_eq shortSet (fun i γ ↦
              (radiusOneCSC q (residueSpan R n i) hq (residueSpan_ge hn i) γ).length)
    have hcast :
        ((∑ A ∈ Sshort,
          (∏ i : Fin R, tupleLen q R n hq hn A i) / diagOrder q R n hq hn A : ℕ) : ℝ) ≤
        ∏ i : Fin R, ((∑ γ ∈ shortSet i,
          (radiusOneCSC q (residueSpan R n i) hq (residueSpan_ge hn i) γ).length : ℕ) : ℝ) := by
      have h1 :
          ((∑ A ∈ Sshort,
            (∏ i : Fin R, tupleLen q R n hq hn A i) / diagOrder q R n hq hn A : ℕ) : ℝ) ≤
          ((∏ i : Fin R, ∑ γ ∈ shortSet i,
            (radiusOneCSC q (residueSpan R n i) hq (residueSpan_ge hn i) γ).length : ℕ) : ℝ) := by
        exact_mod_cast hnat
      simpa [Nat.cast_prod] using h1
    have hprod_le :
        ∏ i : Fin R, ((∑ γ ∈ shortSet i,
          (radiusOneCSC q (residueSpan R n i) hq (residueSpan_ge hn i) γ).length : ℕ) : ℝ) ≤
        ∏ _i : Fin R, ((q : ℝ) ^ h / ((q : ℝ) - 1)) := by
      refine Finset.prod_le_prod₀ (fun i _ ↦ Nat.cast_nonneg _) fun i _ ↦ ?_
      exact (short_cycles_total_length_lt q (residueSpan R n i) hq (residueSpan_ge hn i) hh).le
    calc ((∑ A ∈ Sshort,
            (∏ i : Fin R, tupleLen q R n hq hn A i) / diagOrder q R n hq hn A : ℕ) : ℝ)
        ≤ ∏ i : Fin R, ((∑ γ ∈ shortSet i,
            (radiusOneCSC q (residueSpan R n i) hq (residueSpan_ge hn i) γ).length : ℕ) : ℝ) :=
          hcast
      _ ≤ ∏ _i : Fin R, ((q : ℝ) ^ h / ((q : ℝ) - 1)) := hprod_le
      _ = ((q : ℝ) ^ h / ((q : ℝ) - 1)) ^ R := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  linarith

private lemma productLength_lower (q R n : ℕ) [NeZero q] (hq : 2 ≤ q) (hR : 1 ≤ R)
    (hn : R * (q + 1) ≤ n) :
    (q : ℝ) ^ n / (((n / R + 1 : ℕ) : ℝ) ^ R) ≤ (productLength q R n hq hn : ℝ) := by
  have hprod_pos : (0 : ℝ) < ∏ i : Fin R, (residueSpan R n i : ℝ) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (by have := residueSpan_ge hn i; omega)
  have hden_le : ∏ i : Fin R, (residueSpan R n i : ℝ) ≤ ((n / R + 1 : ℕ) : ℝ) ^ R := by
    calc ∏ i : Fin R, (residueSpan R n i : ℝ)
        ≤ ∏ _i : Fin R, ((n / R + 1 : ℕ) : ℝ) :=
          Finset.prod_le_prod₀ (fun i _ ↦ Nat.cast_nonneg _)
            (fun i _ ↦ Nat.cast_le.mpr (residueSpan_le_div_add_one R n i))
      _ = ((n / R + 1 : ℕ) : ℝ) ^ R := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hlower :
      (q : ℝ) ^ n / (∏ i : Fin R, (residueSpan R n i : ℝ)) ≤ (productLength q R n hq hn : ℝ) := by
    rw [productLength_def, Nat.cast_prod]
    have hpow : (q : ℝ) ^ n = ∏ i : Fin R, (q : ℝ) ^ (residueSpan R n i) := by
      rw [Finset.prod_pow_eq_pow_sum, sum_residueSpan hR n]
    rw [hpow, ← Finset.prod_div_distrib]
    refine Finset.prod_le_prod₀ (fun i _ ↦ div_nonneg (by positivity) (Nat.cast_nonneg _))
      fun i _ ↦ totalCyclicLength_radiusOneCSC_lower q (residueSpan R n i) hq (residueSpan_ge hn i)
  exact (div_le_div_of_nonneg_left (by positivity) hprod_pos hden_le).trans hlower

private lemma tendsto_sqrt_div_atTop {R : ℕ} (hR : 1 ≤ R) :
    Filter.Tendsto (fun n : ℕ ↦ Nat.sqrt (n / R) + 1) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨R * (b * b), fun n hn ↦ ?_⟩
  have hdiv : b * b ≤ n / R := by
    rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
    exact hn
  have hsqrt : b ≤ Nat.sqrt (n / R) := (Nat.le_sqrt).mpr hdiv
  omega

/-- Proposition 3.2 (Part 3, `eq:product-components-asymptotic`): for fixed $q \ge 2$ and
$R \ge 1$, $D(\mathcal{P}_n) \le (1 + o_{q, R}(1)) \frac{P}{\lfloor n / R \rfloor}$ as
$n \to \infty$. -/
theorem numComponents_interleavedCSC_asymptotic (q R : ℕ) [NeZero q] (hq : 2 ≤ q) (hR : 1 ≤ R) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ᶠ n in Filter.atTop, ∀ (hn : R * (q + 1) ≤ n),
        (numComponents (interleavedCSC q R n hq hR hn) : ℝ) ≤
          (1 + ε n) * ((productLength q R n hq hn : ℝ) / ((n / R : ℕ) : ℝ)) := by
  let ε : ℕ → ℝ := fun n ↦
    let s := Nat.sqrt (n / R) + 1
    4 / (s : ℝ) + ((s : ℝ) ^ (2 * R + 2) / (q : ℝ) ^ s) / ((q : ℝ) - 1) ^ R
  refine ⟨ε, ?_, ?_⟩
  · have hs : Filter.Tendsto (fun n : ℕ ↦ Nat.sqrt (n / R) + 1) Filter.atTop Filter.atTop :=
      tendsto_sqrt_div_atTop hR
    have h1 : Filter.Tendsto (fun k : ℕ ↦ (4 : ℝ) / (k : ℝ)) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (4 : ℝ)
    have hq1 : (1 : ℝ) < (q : ℝ) := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    have h2 : Filter.Tendsto
        (fun k : ℕ ↦ ((k : ℝ) ^ (2 * R + 2) / (q : ℝ) ^ k) / ((q : ℝ) - 1) ^ R)
        Filter.atTop (nhds 0) := by
      simpa using
        (tendsto_pow_const_div_const_pow_of_one_lt (2 * R + 2) hq1).div_const (((q : ℝ) - 1) ^ R)
    have hsum : Filter.Tendsto
        (fun k : ℕ ↦ 4 / (k : ℝ) + ((k : ℝ) ^ (2 * R + 2) / (q : ℝ) ^ k) / ((q : ℝ) - 1) ^ R)
        Filter.atTop (nhds 0) := by
      simpa using h1.add h2
    exact hsum.comp hs
  · filter_upwards [Filter.eventually_ge_atTop (9 * R)] with n hn9 hn
    set m := n / R
    set r := Nat.sqrt m
    set s := r + 1
    set h := m - s
    have hm9 : 9 ≤ m := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      exact hn9
    have hr3 : 3 ≤ r := (Nat.le_sqrt).mpr (by omega)
    have hsq_le : r * r ≤ m := Nat.sqrt_le m
    have hm_lt_sq : m < s * s := Nat.lt_succ_sqrt m
    have hs_eq : s = r + 1 := rfl
    have h2s_le_m : 2 * s ≤ m := by nlinarith
    have hs2_le_2m : s * s ≤ 2 * m := by nlinarith
    have hh_pos : 1 ≤ h := by omega
    have hs2_le_4h : s * s ≤ 4 * h := by omega
    have hmh : h + s = m := by omega
    have hbound := numComponents_interleavedCSC_le q R n hq hR hn hh_pos
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hh_rpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh_pos
    have hs_rpos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hP_nonneg : (0 : ℝ) ≤ (productLength q R n hq hn : ℝ) := Nat.cast_nonneg _
    have hterm1 :
        (productLength q R n hq hn : ℝ) / (h : ℝ) ≤
          (1 + 4 / (s : ℝ)) * ((productLength q R n hq hn : ℝ) / (m : ℝ)) := by
      have hratio : (m : ℝ) / (h : ℝ) ≤ 1 + 4 / (s : ℝ) := by
        have hm_eq : (m : ℝ) = (h : ℝ) + (s : ℝ) := by exact_mod_cast hmh.symm
        rw [hm_eq, add_div, div_self hh_rpos.ne']
        have hs_div : (s : ℝ) / (h : ℝ) ≤ 4 / (s : ℝ) := by
          rw [div_le_div_iff₀ hh_rpos hs_rpos]
          have : ((s * s : ℕ) : ℝ) ≤ ((4 * h : ℕ) : ℝ) := Nat.cast_le.mpr hs2_le_4h
          push_cast at this
          linarith
        linarith
      calc (productLength q R n hq hn : ℝ) / (h : ℝ)
          = ((m : ℝ) / (h : ℝ)) * ((productLength q R n hq hn : ℝ) / (m : ℝ)) := by
            field_simp [hm_pos.ne', hh_rpos.ne']
        _ ≤ (1 + 4 / (s : ℝ)) * ((productLength q R n hq hn : ℝ) / (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hratio (div_nonneg hP_nonneg hm_pos.le)
    have hterm2 :
        ((q : ℝ) ^ h / ((q : ℝ) - 1)) ^ R ≤
          (((s : ℝ) ^ (2 * R + 2) / (q : ℝ) ^ s) / ((q : ℝ) - 1) ^ R) *
            ((productLength q R n hq hn : ℝ) / (m : ℝ)) := by
      have hPlow := productLength_lower q R n hq hR hn
      have hRm_le_n : R * m ≤ n := Nat.mul_div_le n R
      have hRh_le_n : R * h ≤ n := le_trans (Nat.mul_le_mul_left R (by omega)) hRm_le_n
      have hs_le_diff : s ≤ n - R * h := by
        have h1 : R * s = R * m - R * h := by
          rw [← Nat.mul_sub_left_distrib]
          congr 1
          omega
        have h2 : s ≤ R * s := Nat.le_mul_of_pos_left s (by omega)
        omega
      have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by
        have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        linarith
      have hpow_le : (q : ℝ) ^ (R * h) * (q : ℝ) ^ s ≤ (q : ℝ) ^ n := by
        rw [← pow_add]
        exact pow_le_pow_right₀ hq_ge1 (by omega)
      have hm_le_s2 : (m : ℝ) ≤ (s : ℝ) ^ 2 := by
        have : m ≤ s * s := hm_lt_sq.le
        have h' : (m : ℝ) ≤ ((s * s : ℕ) : ℝ) := Nat.cast_le.mpr this
        push_cast at h'
        nlinarith
      have hm1_le_s2 : ((m + 1 : ℕ) : ℝ) ≤ (s : ℝ) ^ 2 := by
        have : m + 1 ≤ s * s := hm_lt_sq
        have h' : ((m + 1 : ℕ) : ℝ) ≤ ((s * s : ℕ) : ℝ) := Nat.cast_le.mpr this
        rw [Nat.cast_mul] at h'
        nlinarith
      have hpoly : (m : ℝ) * ((m + 1 : ℕ) : ℝ) ^ R ≤ (s : ℝ) ^ (2 * R + 2) := by
        have h1 : ((m + 1 : ℕ) : ℝ) ^ R ≤ ((s : ℝ) ^ 2) ^ R :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hm1_le_s2 R
        have h2 : (m : ℝ) * ((m + 1 : ℕ) : ℝ) ^ R ≤ (s : ℝ) ^ 2 * ((s : ℝ) ^ 2) ^ R :=
          mul_le_mul hm_le_s2 h1 (pow_nonneg (Nat.cast_nonneg _) R) (by positivity)
        have h3 : (s : ℝ) ^ 2 * ((s : ℝ) ^ 2) ^ R = (s : ℝ) ^ (2 * R + 2) := by
          rw [← pow_mul, ← pow_add, add_comm]
        exact h2.trans_eq h3
      have hmain_num :
          (q : ℝ) ^ (R * h) * (m : ℝ) * ((m + 1 : ℕ) : ℝ) ^ R * (q : ℝ) ^ s ≤
            (s : ℝ) ^ (2 * R + 2) * (q : ℝ) ^ n := by
        calc (q : ℝ) ^ (R * h) * (m : ℝ) * ((m + 1 : ℕ) : ℝ) ^ R * (q : ℝ) ^ s
            = ((m : ℝ) * ((m + 1 : ℕ) : ℝ) ^ R) * ((q : ℝ) ^ (R * h) * (q : ℝ) ^ s) := by ring
          _ ≤ (s : ℝ) ^ (2 * R + 2) * (q : ℝ) ^ n :=
              mul_le_mul hpoly hpow_le (by positivity) (by positivity)
      have hstep1 :
          (q : ℝ) ^ (R * h) ≤
            ((s : ℝ) ^ (2 * R + 2) / (q : ℝ) ^ s) *
              (((q : ℝ) ^ n / (((m + 1 : ℕ) : ℝ) ^ R)) / (m : ℝ)) := by
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ R :=
          pow_pos (Nat.cast_pos.mpr (Nat.succ_pos m)) R
        have hqs_pos : (0 : ℝ) < (q : ℝ) ^ s := pow_pos hq_pos s
        rw [div_mul_div_comm, le_div_iff₀ (mul_pos hqs_pos hm_pos)]
        rw [mul_div_assoc', le_div_iff₀ hm1_pos]
        have hrew : (q : ℝ) ^ (R * h) * ((q : ℝ) ^ s * (m : ℝ)) * ((m + 1 : ℕ) : ℝ) ^ R =
            (q : ℝ) ^ (R * h) * (m : ℝ) * ((m + 1 : ℕ) : ℝ) ^ R * (q : ℝ) ^ s := by ring
        rw [hrew]
        exact hmain_num
      have hstep2 :
          ((q : ℝ) ^ h / ((q : ℝ) - 1)) ^ R = (q : ℝ) ^ (R * h) / ((q : ℝ) - 1) ^ R := by
        rw [div_pow, ← pow_mul, mul_comm h R]
      rw [hstep2]
      calc (q : ℝ) ^ (R * h) / ((q : ℝ) - 1) ^ R
          ≤ (((s : ℝ) ^ (2 * R + 2) / (q : ℝ) ^ s) *
              (((q : ℝ) ^ n / (((m + 1 : ℕ) : ℝ) ^ R)) / (m : ℝ))) / ((q : ℝ) - 1) ^ R :=
            div_le_div_of_nonneg_right hstep1 (pow_nonneg hq1_pos.le R)
        _ = (((s : ℝ) ^ (2 * R + 2) / (q : ℝ) ^ s) / ((q : ℝ) - 1) ^ R) *
              (((q : ℝ) ^ n / (((m + 1 : ℕ) : ℝ) ^ R)) / (m : ℝ)) := by ring
        _ ≤ (((s : ℝ) ^ (2 * R + 2) / (q : ℝ) ^ s) / ((q : ℝ) - 1) ^ R) *
              ((productLength q R n hq hn : ℝ) / (m : ℝ)) := by
            refine mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hPlow hm_pos.le) (by positivity)
    have hcombine :
        (1 + 4 / (s : ℝ)) * ((productLength q R n hq hn : ℝ) / (m : ℝ)) +
        (((s : ℝ) ^ (2 * R + 2) / (q : ℝ) ^ s) / ((q : ℝ) - 1) ^ R) *
          ((productLength q R n hq hn : ℝ) / (m : ℝ)) =
        (1 + ε n) * ((productLength q R n hq hn : ℝ) / (m : ℝ)) := by
      dsimp only [ε, s, m]
      ring
    linarith

end SizeAndAsymptotics

end Papers.arxiv_2606_29236
