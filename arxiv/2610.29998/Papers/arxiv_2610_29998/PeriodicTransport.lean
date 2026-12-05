module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parameshwar R. Pasnoori, "Generalized
   Coordinate Bethe Ansatz and Quantum Integrability of the Time-Dependent Massive Thirring
   Model", arXiv:2610.29998 (v1), https://arxiv.org/abs/2610.29998v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29998.ScalarRecurrence
public import Papers.arxiv_2610_29998.CoxeterExchange
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Topology.Algebra.InfiniteSum.PiProd

/-!
# N-Particle Periodic Transport, Zero Curvature, and Lattice Seam Invariance

Formalization of the $N$-particle periodic transport equations, discrete zero-curvature flatness,
explicit $q$-gamma reference amplitude $A_N(\boldsymbol{\beta})$, and finite-cutoff as well as
analytically damped ($\mathrm{Re}\, z > 0$) seam invariance of the complete rapidity-lattice state
in Section 4.2 of Parameshwar R. Pasnoori, *Generalized Coordinate Bethe Ansatz and Quantum
Integrability of the Time-Dependent Massive Thirring Model* (`arXiv:2610.29998v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_29998.transportK`, `Papers.arxiv_2610_29998.shiftCoord`,
  `Papers.arxiv_2610_29998.cycleToBack`, `Papers.arxiv_2610_29998.cycleToFront`,
  `Papers.arxiv_2610_29998.orderingAmp_periodic_transport_iff`: $N$-particle periodic
  transport operator $\mathcal K_j(\boldsymbol{\beta})$ and equivalence with seam continuity.
* `Papers.arxiv_2610_29998.transportK_flatness`: scalar discrete zero-curvature condition.
* `Papers.arxiv_2610_29998.explicitAN`,
  `Papers.arxiv_2610_29998.explicitAN_solves_transport`,
  `Papers.arxiv_2610_29998.explicitAN_eq_qGamma_prod`: explicit pairwise $\Phi_p$ product
  solution $A_N(\boldsymbol{\beta})$ and its $q$-gamma expression.
* `Papers.arxiv_2610_29998.nParticleLatticeSummand`,
  `Papers.arxiv_2610_29998.nParticleLatticeTerm`,
  `Papers.arxiv_2610_29998.nParticleLatticeSummand_seam_eq`,
  `Papers.arxiv_2610_29998.nParticleLatticeTerm_sum_Icc_seam`: finite-cutoff $N$-particle
  rapidity-lattice state and exact boundary-slice seam identity under $x_j = L \leftrightarrow 0$.
* `Papers.arxiv_2610_29998.dampedNParticleLatticeSummand`,
  `Papers.arxiv_2610_29998.dampedNParticleLatticeTerm`,
  `Papers.arxiv_2610_29998.dampedNParticleLatticeSummand_summable`,
  `Papers.arxiv_2610_29998.dampedNParticleLatticeTerm_summable`,
  `Papers.arxiv_2610_29998.dampedNParticleLatticeTerm_tsum_seam`: analytically damped
  ($\mathrm{Re}\, z > 0$) $N$-particle rapidity-lattice state, proved $\mathbb{Z}^N$ summability,
  and convergent `tsum` seam invariance under $x_j = L \leftrightarrow x_j = 0$.

## Source correspondence

Formalizes lines 1086--1160 (`\label{eq:Ntransport}`--`\label{eq:fullstate}`) of
`NewversionMT_JHEP.tex` (`arXiv:2610.29998v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_29998

/-- $N$-particle periodic transport weight
$\mathcal K_j(\boldsymbol{\beta}) = \prod_{k < j} S_\mu(\beta_j - \beta_k - p)
\prod_{k > j} S_\mu(\beta_j - \beta_k)$. -/
noncomputable def transportK {N : ℕ} (μ p : ℝ) (j : Fin N) (β : Fin N → ℝ) : ℂ :=
  (∏ k ∈ Finset.univ.filter (· < j), scalarSMatrix μ ((β j - β k - p : ℝ) : ℂ)) *
    (∏ k ∈ Finset.univ.filter (j < ·), scalarSMatrix μ ((β j - β k : ℝ) : ℂ))

theorem transportK_def {N : ℕ} (μ p : ℝ) (j : Fin N) (β : Fin N → ℝ) :
    transportK μ p j β =
      (∏ k ∈ Finset.univ.filter (· < j), scalarSMatrix μ ((β j - β k - p : ℝ) : ℂ)) *
        (∏ k ∈ Finset.univ.filter (j < ·), scalarSMatrix μ ((β j - β k : ℝ) : ℂ)) := by rfl

/-- Rapidity-lattice coordinate shift $\boldsymbol{\beta} - p\boldsymbol{e}_j$. -/
def shiftCoord {N : ℕ} (p : ℝ) (j : Fin N) (β : Fin N → ℝ) : Fin N → ℝ :=
  Function.update β j (β j - p)

theorem shiftCoord_def {N : ℕ} (p : ℝ) (j : Fin N) (β : Fin N → ℝ) :
    shiftCoord p j β = Function.update β j (β j - p) := by rfl

private def cycleLastToFirst (N : ℕ) : Equiv.Perm (Fin N) where
  toFun i := if i.1 = 0 then ⟨N - 1, Nat.sub_lt (Fin.pos i) one_pos⟩
    else ⟨i.1 - 1, by have := i.isLt; omega⟩
  invFun i := if hi : i.1 + 1 < N then ⟨i.1 + 1, hi⟩ else ⟨0, Fin.pos i⟩
  left_inv i := Fin.ext (by
    have hi := i.isLt
    dsimp
    by_cases h0 : i.1 = 0
    · have hnot : ¬ (⟨N - 1, Nat.sub_lt (Fin.pos i) one_pos⟩ : Fin N).1 + 1 < N := by
        dsimp; omega
      rw [ite_eq_left h0, dite_eq_right hnot]; exact h0.symm
    · have hyes : (⟨i.1 - 1, by omega⟩ : Fin N).1 + 1 < N := by dsimp; omega
      rw [ite_eq_right h0, dite_eq_left hyes]; dsimp; omega)
  right_inv i := Fin.ext (by
    have hi := i.isLt
    dsimp
    by_cases hlt : i.1 + 1 < N
    · rw [dite_eq_left hlt, ite_eq_right (by dsimp; omega)]; dsimp
    · rw [dite_eq_right hlt, ite_eq_left rfl]; dsimp; omega)

private lemma cycleLastToFirst_zero {N : ℕ} (hN : 0 < N) :
    cycleLastToFirst N ⟨0, hN⟩ = ⟨N - 1, Nat.sub_lt hN one_pos⟩ := by
  ext; simp [cycleLastToFirst]

private lemma cycleLastToFirst_succ {N : ℕ} {i : Fin N} (hi : 0 < i.1) :
    cycleLastToFirst N i = ⟨i.1 - 1, by have := i.isLt; omega⟩ := by
  ext; dsimp [cycleLastToFirst]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi.ne']

private lemma cycleLastToFirst_symm_last {N : ℕ} (hN : 0 < N) :
    (cycleLastToFirst N).symm ⟨N - 1, Nat.sub_lt hN one_pos⟩ = ⟨0, hN⟩ := by
  rw [Equiv.symm_apply_eq]; exact (cycleLastToFirst_zero hN).symm

private lemma cycleLastToFirst_symm_lt {N : ℕ} {i : Fin N} (hi : i.1 < N - 1) :
    (cycleLastToFirst N).symm i = ⟨i.1 + 1, by omega⟩ := by
  rw [Equiv.symm_apply_eq]; ext; dsimp [cycleLastToFirst]

/-- Ordering permutation placing particle `j` at position `N - 1` (at $x_j = L$) while keeping
all other particles in reference order. -/
def cycleToBack {N : ℕ} (j : Fin N) : Equiv.Perm (Fin N) where
  toFun m := if m.1 < j.1 then m else if hm : m.1 + 1 < N then ⟨m.1 + 1, hm⟩ else j
  invFun m := if m = j then ⟨N - 1, Nat.sub_lt (Fin.pos j) one_pos⟩
    else if m.1 < j.1 then m else ⟨m.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩
  left_inv m := Fin.ext (by
    dsimp; have hm := m.isLt; have hj := j.isLt
    by_cases hm1 : m.1 < j.1
    · have hne : m ≠ j := Fin.ext_iff.not.mpr (by omega)
      simp [hm1, hne]
    · by_cases hm2 : m.1 + 1 < N
      · have hne : (⟨m.1 + 1, hm2⟩ : Fin N) ≠ j := Fin.ext_iff.not.mpr (by dsimp; omega)
        have hnlt : ¬ m.1 + 1 < j.1 := by omega
        simp [hm1, hm2, hne, hnlt]
      · simp [hm1, hm2]; omega)
  right_inv m := Fin.ext (by
    dsimp; have hm := m.isLt; have hj := j.isLt
    by_cases hmj : m = j
    · subst hmj; simp only [↓reduceIte]; split_ifs <;> omega
    · by_cases hm1 : m.1 < j.1
      · simp [hmj, hm1]
      · have hmgt : j.1 < m.1 := by have : m.1 ≠ j.1 := fun h ↦ hmj (Fin.ext h); omega
        have hnlt : ¬ m.1 - 1 < j.1 := by omega
        have hlt : m.1 - 1 + 1 < N := by omega
        simp [hmj, hm1, hnlt, hlt]; omega)

/-- Ordering permutation placing particle `j` at position `0` (at $x_j = 0$) while keeping
all other particles in reference order. -/
def cycleToFront {N : ℕ} (j : Fin N) : Equiv.Perm (Fin N) :=
  cycleToBack j * cycleLastToFirst N

private lemma cycleToBack_last {N : ℕ} (j : Fin N) :
    cycleToBack j ⟨N - 1, Nat.sub_lt (Fin.pos j) one_pos⟩ = j := by
  dsimp [cycleToBack]; have hj := j.isLt; split_ifs <;> omega

private lemma orderingAmp_seam_rel {N : ℕ} {μ : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi)
    (ARef : (Fin N → ℝ) → ℂ) (p : ℝ) (j : Fin N) (PL : Equiv.Perm (Fin N))
    (hPL : PL ⟨N - 1, Nat.sub_lt (Fin.pos j) one_pos⟩ = j) (β : Fin N → ℝ) :
    let P0 := PL * cycleLastToFirst N
    let otherProd := ∏ pr ∈ (permInversions PL).filter (fun pr ↦ pr.1 ≠ j ∧ pr.2 ≠ j),
      scalarSMatrix μ ((β pr.1 - β pr.2 : ℝ) : ℂ)
    orderingAmp μ ARef PL β =
        otherProd * (∏ k ∈ Finset.univ.filter (j < ·), scalarSMatrix μ ((β j - β k : ℝ) : ℂ)) *
          ARef β ∧
      orderingAmp μ ARef P0 (shiftCoord p j β) =
        otherProd *
          (∏ k ∈ Finset.univ.filter (· < j),
            (scalarSMatrix μ ((β j - β k - p : ℝ) : ℂ))⁻¹) *
          ARef (shiftCoord p j β) := by
  let P0 := PL * cycleLastToFirst N
  have hN : 0 < N := Fin.pos j
  have hPLj : PL.symm j = ⟨N - 1, Nat.sub_lt hN one_pos⟩ := PL.symm_apply_eq.mpr hPL.symm
  have hP0symm : P0.symm = (cycleLastToFirst N).symm * PL.symm := mul_inv_rev _ _
  have hP0j : P0.symm j = ⟨0, hN⟩ := by
    rw [hP0symm, Equiv.Perm.coe_mul, Function.comp_apply, hPLj, cycleLastToFirst_symm_last hN]
  have hP0_ne : ∀ u : Fin N, u ≠ j → (P0.symm u).1 = (PL.symm u).1 + 1 := by
    intro u hu
    have hlt : (PL.symm u).1 < N - 1 := by
      have hne : PL.symm u ≠ ⟨N - 1, Nat.sub_lt hN one_pos⟩ :=
        fun h ↦ hu (PL.symm.injective (h.trans hPLj.symm))
      have := (PL.symm u).isLt; have := Fin.ext_iff.not.mp hne; dsimp at this; omega
    rw [hP0symm, Equiv.Perm.coe_mul, Function.comp_apply, cycleLastToFirst_symm_lt hlt]
  have hother_eq : (permInversions P0).filter (fun pr ↦ pr.1 ≠ j ∧ pr.2 ≠ j) =
      (permInversions PL).filter (fun pr ↦ pr.1 ≠ j ∧ pr.2 ≠ j) := by
    ext ⟨u, v⟩; simp only [Finset.mem_filter, permInversions_def, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨huv, hP0⟩, hu, hv⟩
      exact ⟨⟨huv, Fin.lt_def.mpr (by
        have h := Fin.lt_def.mp hP0; rw [hP0_ne u hu, hP0_ne v hv] at h; omega)⟩, hu, hv⟩
    · rintro ⟨⟨huv, hPL'⟩, hu, hv⟩
      exact ⟨⟨huv, Fin.lt_def.mpr (by
        have h := Fin.lt_def.mp hPL'; rw [hP0_ne u hu, hP0_ne v hv]; omega)⟩, hu, hv⟩
  have hPL_j : (permInversions PL).filter (fun pr ↦ ¬(pr.1 ≠ j ∧ pr.2 ≠ j)) =
      (Finset.univ.filter (j < ·)).image (fun k ↦ (j, k)) := by
    ext ⟨u, v⟩; simp only [Finset.mem_filter, permInversions_def, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.ext_iff]
    constructor
    · rintro ⟨⟨huv, hord⟩, hnot⟩
      by_cases hu : u = j
      · subst hu; exact ⟨v, huv, rfl, rfl⟩
      · have hv : v = j := by by_contra h; exact hnot ⟨hu, h⟩
        subst hv; exfalso
        have : (PL.symm u).1 < N - 1 := by
          have hne : PL.symm u ≠ ⟨N - 1, Nat.sub_lt hN one_pos⟩ :=
            fun h ↦ hu (PL.symm.injective (h.trans hPLj.symm))
          have := (PL.symm u).isLt; have := Fin.ext_iff.not.mp hne; dsimp at this; omega
        have := Fin.lt_def.mp hord; rw [hPLj] at this; dsimp at this; omega
    · rintro ⟨k, hk, rfl, rfl⟩
      refine ⟨⟨hk, Fin.lt_def.mpr ?_⟩, fun ⟨hj, _⟩ ↦ hj rfl⟩
      have hne : PL.symm k ≠ ⟨N - 1, Nat.sub_lt hN one_pos⟩ :=
        fun h ↦ hk.ne (PL.symm.injective (h.trans hPLj.symm)).symm
      have := (PL.symm k).isLt; have := Fin.ext_iff.not.mp hne; rw [hPLj]; dsimp at this ⊢; omega
  have hP0_j : (permInversions P0).filter (fun pr ↦ ¬(pr.1 ≠ j ∧ pr.2 ≠ j)) =
      (Finset.univ.filter (· < j)).image (fun k ↦ (k, j)) := by
    ext ⟨u, v⟩; simp only [Finset.mem_filter, permInversions_def, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.ext_iff]
    constructor
    · rintro ⟨⟨huv, hord⟩, hnot⟩
      by_cases hv : v = j
      · subst hv; exact ⟨u, huv, rfl, rfl⟩
      · have hu : u = j := by by_contra h; exact hnot ⟨h, hv⟩
        subst hu; exfalso
        have := Fin.lt_def.mp hord; rw [hP0j] at this; dsimp at this; omega
    · rintro ⟨k, hk, rfl, rfl⟩
      refine ⟨⟨hk, Fin.lt_def.mpr ?_⟩, fun ⟨_, hj⟩ ↦ hj rfl⟩
      rw [hP0j, hP0_ne k hk.ne]; dsimp; omega
  have hsplitL := (Finset.prod_filter_mul_prod_filter_not (permInversions PL)
    (fun pr ↦ pr.1 ≠ j ∧ pr.2 ≠ j) (fun pr ↦ scalarSMatrix μ ((β pr.1 - β pr.2 : ℝ) : ℂ))).symm
  have hsplit0 := (Finset.prod_filter_mul_prod_filter_not (permInversions P0)
    (fun pr ↦ pr.1 ≠ j ∧ pr.2 ≠ j)
    (fun pr ↦ scalarSMatrix μ (((shiftCoord p j β) pr.1 - (shiftCoord p j β) pr.2 : ℝ) : ℂ))).symm
  have hother_shift :
      ∏ pr ∈ (permInversions P0).filter (fun pr ↦ pr.1 ≠ j ∧ pr.2 ≠ j),
          scalarSMatrix μ (((shiftCoord p j β) pr.1 - (shiftCoord p j β) pr.2 : ℝ) : ℂ) =
        ∏ pr ∈ (permInversions PL).filter (fun pr ↦ pr.1 ≠ j ∧ pr.2 ≠ j),
          scalarSMatrix μ ((β pr.1 - β pr.2 : ℝ) : ℂ) := by
    rw [hother_eq]
    refine Finset.prod_congr rfl fun pr hpr ↦ ?_
    obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hpr
    rw [shiftCoord_def, Function.update_of_ne h1, Function.update_of_ne h2]
  have hjL : ∏ pr ∈ (permInversions PL).filter (fun pr ↦ ¬(pr.1 ≠ j ∧ pr.2 ≠ j)),
        scalarSMatrix μ ((β pr.1 - β pr.2 : ℝ) : ℂ) =
      ∏ k ∈ Finset.univ.filter (j < ·), scalarSMatrix μ ((β j - β k : ℝ) : ℂ) := by
    rw [hPL_j, Finset.prod_image]; intro a _ b _ h; exact (Prod.ext_iff.mp h).2
  have hj0 : ∏ pr ∈ (permInversions P0).filter (fun pr ↦ ¬(pr.1 ≠ j ∧ pr.2 ≠ j)),
        scalarSMatrix μ (((shiftCoord p j β) pr.1 - (shiftCoord p j β) pr.2 : ℝ) : ℂ) =
      ∏ k ∈ Finset.univ.filter (· < j), (scalarSMatrix μ ((β j - β k - p : ℝ) : ℂ))⁻¹ := by
    rw [hP0_j, Finset.prod_image]
    · refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_filter.mp hk).2.ne
      rw [shiftCoord_def, Function.update_of_ne hkj, Function.update_self,
        scalarSMatrix_inv_real hμ₀ hμπ]
      congr 1; push_cast; ring
    · intro a _ b _ h; exact (Prod.ext_iff.mp h).1
  refine ⟨?_, ?_⟩
  · rw [orderingAmp_def, hsplitL, hjL]
  · rw [orderingAmp_def, hsplit0, hother_shift, hj0]

/-- Periodic boundary transport equivalence: matching the
`cycleToBack j` amplitude at $\boldsymbol{\beta}$ with the `cycleToFront j` amplitude at
$\boldsymbol{\beta} - p\boldsymbol{e}_j$ is equivalent to $A_{\mathrm{ref}}(\boldsymbol{\beta} -
p\boldsymbol{e}_j) = \mathcal K_j(\boldsymbol{\beta}) A_{\mathrm{ref}}(\boldsymbol{\beta})$. -/
theorem orderingAmp_periodic_transport_iff {N : ℕ} {μ : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi)
    (ARef : (Fin N → ℝ) → ℂ) (p : ℝ) (j : Fin N) (β : Fin N → ℝ) :
    orderingAmp μ ARef (cycleToBack j) β =
        orderingAmp μ ARef (cycleToFront j) (shiftCoord p j β) ↔
      ARef (shiftCoord p j β) = transportK μ p j β * ARef β := by
  have hseam := orderingAmp_seam_rel hμ₀ hμπ ARef p j (cycleToBack j) (cycleToBack_last j) β
  change orderingAmp μ ARef (cycleToBack j) β = _ ∧
    orderingAmp μ ARef (cycleToFront j) (shiftCoord p j β) = _ at hseam
  have hother : ∏ pr ∈ (permInversions (cycleToBack j)).filter (fun pr ↦ pr.1 ≠ j ∧ pr.2 ≠ j),
      scalarSMatrix μ ((β pr.1 - β pr.2 : ℝ) : ℂ) = 1 := by
    have hem : (permInversions (cycleToBack j)).filter (fun pr ↦ pr.1 ≠ j ∧ pr.2 ≠ j) = ∅ := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, permInversions_def, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      rintro ⟨⟨huv, hord⟩, hu, hv⟩
      have hval : ∀ w : Fin N, w ≠ j →
          ((cycleToBack j).symm w).1 = if w.1 < j.1 then w.1 else w.1 - 1 := fun w hw ↦ by
        dsimp [cycleToBack]; rw [ite_eq_right hw]; split_ifs <;> rfl
      have huv' := Fin.lt_def.mp huv
      have hord' := Fin.lt_def.mp hord
      rw [hval v hv, hval u hu] at hord'
      have hu_ne : u.1 ≠ j.1 := Fin.val_ne_of_ne hu
      have hv_ne : v.1 ≠ j.1 := Fin.val_ne_of_ne hv
      split_ifs at hord' <;> omega
    rw [hem, Finset.prod_empty]
  rw [hseam.1, hseam.2, hother, one_mul, one_mul, transportK_def]
  have hprod_ne : ∏ k ∈ Finset.univ.filter (· < j),
      scalarSMatrix μ ((β j - β k - p : ℝ) : ℂ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ scalarSMatrix_ne_zero_real hμ₀ hμπ _
  rw [Finset.prod_inv_distrib]
  constructor
  · intro h
    have hmul := congrArg ((∏ k ∈ Finset.univ.filter (· < j),
      scalarSMatrix μ ((β j - β k - p : ℝ) : ℂ)) * ·) h.symm
    rw [← mul_assoc, mul_inv_cancel₀ hprod_ne, one_mul] at hmul
    rw [hmul]; ring
  · intro h; rw [h]
    calc (∏ k ∈ Finset.univ.filter (j < ·), scalarSMatrix μ ((β j - β k : ℝ) : ℂ)) * ARef β
        = (∏ k ∈ Finset.univ.filter (· < j),
            scalarSMatrix μ ((β j - β k - p : ℝ) : ℂ))⁻¹ *
            ((∏ k ∈ Finset.univ.filter (· < j),
              scalarSMatrix μ ((β j - β k - p : ℝ) : ℂ)) *
              (∏ k ∈ Finset.univ.filter (j < ·), scalarSMatrix μ ((β j - β k : ℝ) : ℂ)) *
              ARef β) := by
          rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hprod_ne, one_mul]
      _ = _ := by ring

private lemma transportK_flatness_lt {N : ℕ} {μ : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi)
    (p : ℝ) {i j : Fin N} (hij : i < j) (β : Fin N → ℝ) :
    transportK μ p i (shiftCoord p j β) * transportK μ p j β =
      transportK μ p j (shiftCoord p i β) * transportK μ p i β := by
  rw [transportK_def, transportK_def, transportK_def, transportK_def]
  have hj_mem : j ∈ Finset.univ.filter (i < ·) := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩
  have hi_mem : i ∈ Finset.univ.filter (· < j) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩
  have h1 : (∏ k ∈ Finset.univ.filter (· < i),
        scalarSMatrix μ (((shiftCoord p j β) i - (shiftCoord p j β) k - p : ℝ) : ℂ)) =
      ∏ k ∈ Finset.univ.filter (· < i), scalarSMatrix μ ((β i - β k - p : ℝ) : ℂ) := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [shiftCoord_def, Function.update_of_ne hij.ne,
      Function.update_of_ne ((Finset.mem_filter.mp hk).2.trans hij).ne]
  have h2 : (∏ k ∈ Finset.univ.filter (i < ·),
        scalarSMatrix μ (((shiftCoord p j β) i - (shiftCoord p j β) k : ℝ) : ℂ)) =
      scalarSMatrix μ ((β i - β j + p : ℝ) : ℂ) *
        ∏ k ∈ (Finset.univ.filter (i < ·)).erase j, scalarSMatrix μ ((β i - β k : ℝ) : ℂ) := by
    rw [← Finset.mul_prod_erase _ _ hj_mem, shiftCoord_def, Function.update_of_ne hij.ne,
      Function.update_self]
    congr 1
    · congr 1; push_cast; ring
    · refine Finset.prod_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  have h3 : (∏ k ∈ Finset.univ.filter (i < ·), scalarSMatrix μ ((β i - β k : ℝ) : ℂ)) =
      scalarSMatrix μ ((β i - β j : ℝ) : ℂ) *
        ∏ k ∈ (Finset.univ.filter (i < ·)).erase j, scalarSMatrix μ ((β i - β k : ℝ) : ℂ) :=
    (Finset.mul_prod_erase _ _ hj_mem).symm
  have h4 : (∏ k ∈ Finset.univ.filter (· < j),
        scalarSMatrix μ (((shiftCoord p i β) j - (shiftCoord p i β) k - p : ℝ) : ℂ)) =
      scalarSMatrix μ ((β j - β i : ℝ) : ℂ) *
        ∏ k ∈ (Finset.univ.filter (· < j)).erase i,
          scalarSMatrix μ ((β j - β k - p : ℝ) : ℂ) := by
    rw [← Finset.mul_prod_erase _ _ hi_mem, shiftCoord_def, Function.update_of_ne hij.ne',
      Function.update_self]
    congr 1
    · congr 1; push_cast; ring
    · refine Finset.prod_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  have h5 : (∏ k ∈ Finset.univ.filter (· < j), scalarSMatrix μ ((β j - β k - p : ℝ) : ℂ)) =
      scalarSMatrix μ ((β j - β i - p : ℝ) : ℂ) *
        ∏ k ∈ (Finset.univ.filter (· < j)).erase i,
          scalarSMatrix μ ((β j - β k - p : ℝ) : ℂ) :=
    (Finset.mul_prod_erase _ _ hi_mem).symm
  have h6 : (∏ k ∈ Finset.univ.filter (j < ·),
        scalarSMatrix μ (((shiftCoord p i β) j - (shiftCoord p i β) k : ℝ) : ℂ)) =
      ∏ k ∈ Finset.univ.filter (j < ·), scalarSMatrix μ ((β j - β k : ℝ) : ℂ) := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [shiftCoord_def, Function.update_of_ne hij.ne',
      Function.update_of_ne (hij.trans (Finset.mem_filter.mp hk).2).ne']
  have hu1 : scalarSMatrix μ ((β i - β j + p : ℝ) : ℂ) *
      scalarSMatrix μ ((β j - β i - p : ℝ) : ℂ) = 1 := by
    rw [show ((β j - β i - p : ℝ) : ℂ) = -((β i - β j + p : ℝ) : ℂ) by push_cast; ring]
    exact scalarSMatrix_unitarity_real hμ₀ hμπ _
  have hu2 : scalarSMatrix μ ((β j - β i : ℝ) : ℂ) *
      scalarSMatrix μ ((β i - β j : ℝ) : ℂ) = 1 := by
    rw [show ((β i - β j : ℝ) : ℂ) = -((β j - β i : ℝ) : ℂ) by push_cast; ring]
    exact scalarSMatrix_unitarity_real hμ₀ hμπ _
  rw [h1, h2, h3, h4, h5, h6]
  linear_combination
    ((∏ k ∈ Finset.univ.filter (· < i), scalarSMatrix μ ((β i - β k - p : ℝ) : ℂ)) *
      (∏ k ∈ (Finset.univ.filter (i < ·)).erase j, scalarSMatrix μ ((β i - β k : ℝ) : ℂ)) *
      (∏ k ∈ (Finset.univ.filter (· < j)).erase i, scalarSMatrix μ ((β j - β k - p : ℝ) : ℂ)) *
      (∏ k ∈ Finset.univ.filter (j < ·), scalarSMatrix μ ((β j - β k : ℝ) : ℂ))) * (hu1 - hu2)

/-- Discrete zero-curvature condition:
$\mathcal K_i(\boldsymbol{\beta} - p\boldsymbol{e}_j)\mathcal K_j(\boldsymbol{\beta}) =
\mathcal K_j(\boldsymbol{\beta} - p\boldsymbol{e}_i)\mathcal K_i(\boldsymbol{\beta})$
for $i \ne j$ and $0 < \mu < \pi$. -/
theorem transportK_flatness {N : ℕ} {μ : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi)
    (p : ℝ) {i j : Fin N} (hij : i ≠ j) (β : Fin N → ℝ) :
    transportK μ p i (shiftCoord p j β) * transportK μ p j β =
      transportK μ p j (shiftCoord p i β) * transportK μ p i β := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact transportK_flatness_lt hμ₀ hμπ p hlt β
  · exact absurd rfl hij
  · exact (transportK_flatness_lt hμ₀ hμπ p hgt β).symm

/-- Explicit $N$-particle reference amplitude
$A_N(\boldsymbol{\beta}) = \prod_{0 \le i < j < N} \Phi_p(\beta_i - \beta_j)$. -/
noncomputable def explicitAN {N : ℕ} (μ p : ℝ) (β : Fin N → ℝ) : ℂ :=
  ∏ u ∈ Finset.univ.filter (fun u : Fin N × Fin N ↦ u.1 < u.2), phiP μ p (β u.1 - β u.2)

theorem explicitAN_def {N : ℕ} (μ p : ℝ) (β : Fin N → ℝ) :
    explicitAN μ p β =
      ∏ u ∈ Finset.univ.filter (fun u : Fin N × Fin N ↦ u.1 < u.2),
        phiP μ p (β u.1 - β u.2) := by rfl

/-- Exact solution of the $N$-particle periodic transport system:
$A_N(\boldsymbol{\beta} - p\boldsymbol{e}_j) =
\mathcal K_j(\boldsymbol{\beta}) A_N(\boldsymbol{\beta})$. -/
theorem explicitAN_solves_transport {N : ℕ} {μ p : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi)
    (hp : 0 < p) (j : Fin N) (β : Fin N → ℝ) :
    explicitAN μ p (shiftCoord p j β) = transportK μ p j β * explicitAN μ p β := by
  let pairs := Finset.univ.filter (fun u : Fin N × Fin N ↦ u.1 < u.2)
  have hsplit1 : ∀ f : Fin N × Fin N → ℂ,
      ∏ u ∈ pairs, f u =
        (∏ u ∈ pairs.filter (fun u ↦ u.1 ≠ j ∧ u.2 ≠ j), f u) *
        (∏ u ∈ pairs.filter (fun u ↦ ¬(u.1 ≠ j ∧ u.2 ≠ j)), f u) :=
    fun f ↦ (Finset.prod_filter_mul_prod_filter_not pairs _ f).symm
  have hsplit2 : ∀ f : Fin N × Fin N → ℂ,
      ∏ u ∈ pairs.filter (fun u ↦ ¬(u.1 ≠ j ∧ u.2 ≠ j)), f u =
        (∏ u ∈ (pairs.filter (fun u ↦ ¬(u.1 ≠ j ∧ u.2 ≠ j))).filter (fun u ↦ u.1 = j), f u) *
        (∏ u ∈ (pairs.filter (fun u ↦ ¬(u.1 ≠ j ∧ u.2 ≠ j))).filter (fun u ↦ u.1 ≠ j), f u) :=
    fun f ↦ (Finset.prod_filter_mul_prod_filter_not _ _ f).symm
  have hS1 : (pairs.filter (fun u ↦ ¬(u.1 ≠ j ∧ u.2 ≠ j))).filter (fun u ↦ u.1 = j) =
      (Finset.univ.filter (j < ·)).image (fun k ↦ (j, k)) := by
    ext ⟨u, v⟩; simp only [Finset.mem_filter, pairs, Finset.mem_univ, true_and, Finset.mem_image,
      Prod.ext_iff]
    constructor
    · rintro ⟨⟨huv, _⟩, rfl⟩; exact ⟨v, huv, rfl, rfl⟩
    · rintro ⟨k, hk, rfl, rfl⟩; exact ⟨⟨hk, fun ⟨h, _⟩ ↦ h rfl⟩, rfl⟩
  have hS2 : (pairs.filter (fun u ↦ ¬(u.1 ≠ j ∧ u.2 ≠ j))).filter (fun u ↦ u.1 ≠ j) =
      (Finset.univ.filter (· < j)).image (fun k ↦ (k, j)) := by
    ext ⟨u, v⟩; simp only [Finset.mem_filter, pairs, Finset.mem_univ, true_and, Finset.mem_image,
      Prod.ext_iff]
    constructor
    · rintro ⟨⟨huv, hnot⟩, hu⟩
      have hv : v = j := by by_contra h; exact hnot ⟨hu, h⟩
      subst hv; exact ⟨u, huv, rfl, rfl⟩
    · rintro ⟨k, hk, rfl, rfl⟩; exact ⟨⟨hk, fun ⟨_, h⟩ ↦ h rfl⟩, hk.ne⟩
  have hP0 : (∏ u ∈ pairs.filter (fun u ↦ u.1 ≠ j ∧ u.2 ≠ j),
        phiP μ p ((shiftCoord p j β) u.1 - (shiftCoord p j β) u.2)) =
      ∏ u ∈ pairs.filter (fun u ↦ u.1 ≠ j ∧ u.2 ≠ j), phiP μ p (β u.1 - β u.2) := by
    refine Finset.prod_congr rfl fun u hu ↦ ?_
    obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hu
    rw [shiftCoord_def, Function.update_of_ne h1, Function.update_of_ne h2]
  have hP1 : (∏ u ∈ (pairs.filter (fun u ↦ ¬(u.1 ≠ j ∧ u.2 ≠ j))).filter (fun u ↦ u.1 = j),
        phiP μ p ((shiftCoord p j β) u.1 - (shiftCoord p j β) u.2)) =
      (∏ k ∈ Finset.univ.filter (j < ·), scalarSMatrix μ ((β j - β k : ℝ) : ℂ)) *
        ∏ u ∈ (pairs.filter (fun u ↦ ¬(u.1 ≠ j ∧ u.2 ≠ j))).filter (fun u ↦ u.1 = j),
          phiP μ p (β u.1 - β u.2) := by
    rw [hS1, Finset.prod_image (fun a _ b _ h ↦ (Prod.ext_iff.mp h).2),
      Finset.prod_image (fun a _ b _ h ↦ (Prod.ext_iff.mp h).2), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hjk : j ≠ k := (Finset.mem_filter.mp hk).2.ne
    rw [shiftCoord_def, Function.update_self, Function.update_of_ne hjk.symm,
      show β j - p - β k = (β j - β k) - p by ring, phiP_recurrence hμ₀ hμπ hp]
  have hP2 : (∏ u ∈ (pairs.filter (fun u ↦ ¬(u.1 ≠ j ∧ u.2 ≠ j))).filter (fun u ↦ u.1 ≠ j),
        phiP μ p ((shiftCoord p j β) u.1 - (shiftCoord p j β) u.2)) =
      (∏ k ∈ Finset.univ.filter (· < j), scalarSMatrix μ ((β j - β k - p : ℝ) : ℂ)) *
        ∏ u ∈ (pairs.filter (fun u ↦ ¬(u.1 ≠ j ∧ u.2 ≠ j))).filter (fun u ↦ u.1 ≠ j),
          phiP μ p (β u.1 - β u.2) := by
    rw [hS2, Finset.prod_image (fun a _ b _ h ↦ (Prod.ext_iff.mp h).1),
      Finset.prod_image (fun a _ b _ h ↦ (Prod.ext_iff.mp h).1), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_filter.mp hk).2.ne
    rw [shiftCoord_def, Function.update_of_ne hkj, Function.update_self,
      show β k - (β j - p) = (β k - β j) + p by ring, phiP_add_step hμ₀ hμπ hp,
      scalarSMatrix_inv_real hμ₀ hμπ]
    congr 2; push_cast; ring
  rw [explicitAN_def, explicitAN_def]
  change ∏ u ∈ pairs, phiP μ p ((shiftCoord p j β) u.1 - (shiftCoord p j β) u.2) =
    transportK μ p j β * ∏ u ∈ pairs, phiP μ p (β u.1 - β u.2)
  rw [hsplit1, hsplit2, hP0, hP1, hP2, transportK_def, hsplit1 (fun u ↦ phiP μ p (β u.1 - β u.2)),
    hsplit2 (fun u ↦ phiP μ p (β u.1 - β u.2))]
  ring

/-- Explicit $q$-gamma product formula for `explicitAN`. -/
theorem explicitAN_eq_qGamma_prod {N : ℕ} {μ p : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi)
    (hp : 0 < p) (β : Fin N → ℝ) :
    explicitAN μ p β =
      ∏ u ∈ Finset.univ.filter (fun u : Fin N × Fin N ↦ u.1 < u.2),
        (Complex.exp (-etaQ μ p * ((β u.1 - β u.2 : ℝ) : ℂ)) *
          ((1 - qParam p : ℝ) : ℂ) ^ (2 * etaQ μ p) *
          (QCalculus.qGamma (qParam p) (zetaQ p ((β u.1 - β u.2 : ℝ) : ℂ) + etaQ μ p) /
            QCalculus.qGamma (qParam p) (zetaQ p ((β u.1 - β u.2 : ℝ) : ℂ) - etaQ μ p))) := by
  rw [explicitAN_def]
  exact Finset.prod_congr rfl fun u _ ↦ phiP_eq_qGamma hμ₀ hμπ hp (β u.1 - β u.2)

/-- Individual $(\sigma, \boldsymbol{n})$ summand of the $N$-particle rapidity-lattice CBA state
at lattice origin $\boldsymbol{\beta}_0$. -/
noncomputable def nParticleLatticeSummand {N : ℕ} (m₀ κ L : ℝ) (β₀ : Fin N → ℝ)
    (A : Equiv.Perm (Fin N) → (Fin N → ℝ) → ℂ) (n : Fin N → ℤ) (x : Fin N → ℝ)
    (t : ℝ) (a : Fin N → SpinorComp) (σ : Equiv.Perm (Fin N)) : ℂ :=
  ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    (∏ k : Fin N,
      hatSpinor m₀ κ (β₀ k + rapidityStep κ L * (n k : ℝ)) (x (σ k)) t (a (σ k))) *
    (∑ Q : Equiv.Perm (Fin N),
      A Q (fun k ↦ β₀ k + rapidityStep κ L * (n k : ℝ)) * orderingIndicator Q (x ∘ σ))

theorem nParticleLatticeSummand_def {N : ℕ} (m₀ κ L : ℝ) (β₀ : Fin N → ℝ)
    (A : Equiv.Perm (Fin N) → (Fin N → ℝ) → ℂ) (n : Fin N → ℤ) (x : Fin N → ℝ)
    (t : ℝ) (a : Fin N → SpinorComp) (σ : Equiv.Perm (Fin N)) :
    nParticleLatticeSummand m₀ κ L β₀ A n x t a σ =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (∏ k : Fin N,
          hatSpinor m₀ κ (β₀ k + rapidityStep κ L * (n k : ℝ)) (x (σ k)) t (a (σ k))) *
        (∑ Q : Equiv.Perm (Fin N),
          A Q (fun k ↦ β₀ k + rapidityStep κ L * (n k : ℝ)) *
            orderingIndicator Q (x ∘ σ)) := by rfl

/-- Lattice term $\Psi_{\boldsymbol{\beta}_0 + p\boldsymbol{n}}^{\boldsymbol{a}}(\boldsymbol{x}, t)$
entering the formal Jackson-type sum. -/
noncomputable def nParticleLatticeTerm {N : ℕ} (m₀ κ L : ℝ) (β₀ : Fin N → ℝ)
    (A : Equiv.Perm (Fin N) → (Fin N → ℝ) → ℂ) (n : Fin N → ℤ) (x : Fin N → ℝ)
    (t : ℝ) (a : Fin N → SpinorComp) : ℂ :=
  nParticlePsi m₀ κ (fun k ↦ β₀ k + rapidityStep κ L * (n k : ℝ)) A x t a

theorem nParticleLatticeTerm_def {N : ℕ} (m₀ κ L : ℝ) (β₀ : Fin N → ℝ)
    (A : Equiv.Perm (Fin N) → (Fin N → ℝ) → ℂ) (n : Fin N → ℤ) (x : Fin N → ℝ)
    (t : ℝ) (a : Fin N → SpinorComp) :
    nParticleLatticeTerm m₀ κ L β₀ A n x t a =
      nParticlePsi m₀ κ (fun k ↦ β₀ k + rapidityStep κ L * (n k : ℝ)) A x t a := by rfl

theorem nParticleLatticeTerm_eq_sum_summand {N : ℕ} (m₀ κ L : ℝ) (β₀ : Fin N → ℝ)
    (A : Equiv.Perm (Fin N) → (Fin N → ℝ) → ℂ) (n : Fin N → ℤ) (x : Fin N → ℝ)
    (t : ℝ) (a : Fin N → SpinorComp) :
    nParticleLatticeTerm m₀ κ L β₀ A n x t a =
      ∑ σ : Equiv.Perm (Fin N), nParticleLatticeSummand m₀ κ L β₀ A n x t a σ := by
  rw [nParticleLatticeTerm_def, nParticlePsi_def]
  exact Finset.sum_congr rfl fun σ _ ↦ (nParticleLatticeSummand_def ..).symm

private lemma exists_strictMono_of_injective {N : ℕ} {f : Fin N → ℝ} (hf : Function.Injective f) :
    ∃ P : Equiv.Perm (Fin N), StrictMono (f ∘ P) := by
  classical
  let s : Finset ℝ := Finset.univ.image f
  have hs : s.card = N := by rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  let e1 : Fin N ≃ ↥s := Equiv.ofBijective
    (fun i ↦ ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
    ⟨fun a b h ↦ hf (Subtype.ext_iff.mp h), fun ⟨y, hy⟩ ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨i, rfl⟩⟩
  let e2 : Fin N ≃o ↥s := s.orderIsoOfFin hs
  refine ⟨e2.toEquiv.trans e1.symm, fun a b hab ↦ ?_⟩
  have hval : ∀ m : Fin N, f ((e2.toEquiv.trans e1.symm) m) = (e2 m : ℝ) := fun m ↦
    congrArg Subtype.val (e1.apply_symm_apply (e2 m))
  rw [Function.comp_apply, Function.comp_apply, hval a, hval b]
  exact e2.strictMono hab

private lemma hatSpinor_winding_step (m₀ κ L β x t : ℝ) (c : SpinorComp) :
    hatSpinor m₀ κ β (x + L) t c = hatSpinor m₀ κ (β - rapidityStep κ L) x t c := by
  have h1 : β - κ * (x + L) = (β - rapidityStep κ L) - κ * x := by rw [rapidityStep_def]; ring
  have h2 : (β : ℂ) - (κ : ℂ) * ((x + L : ℝ) : ℂ) =
      ((β - rapidityStep κ L : ℝ) : ℂ) - (κ : ℂ) * (x : ℂ) := by
    rw [rapidityStep_def]; push_cast; ring
  cases c
  · rw [hatSpinor_apply_R, hatSpinor_apply_R, h1, h2]
  · rw [hatSpinor_apply_L, hatSpinor_apply_L, h1, h2]

/-- Seam invariance of each $(\sigma, \boldsymbol{n})$ summand of the $N$-particle rapidity-lattice
state: evaluating at $x_j = L$ with lattice label $\boldsymbol{n}$ equals evaluating at $x_j = 0$
with shifted lattice label $\boldsymbol{n} - \boldsymbol{e}_{\sigma^{-1}(j)}$. -/
theorem nParticleLatticeSummand_seam_eq {N : ℕ} {μ m₀ κ L : ℝ} (hμ₀ : 0 < μ)
    (hμπ : μ < Real.pi) (hκ : 0 < κ) (hL : 0 < L) (j : Fin N) (β₀ : Fin N → ℝ)
    (n : Fin N → ℤ) (x : Fin N → ℝ) (t : ℝ) (a : Fin N → SpinorComp)
    (σ : Equiv.Perm (Fin N))
    (hx_inj : ∀ k₁ k₂ : Fin N, k₁ ≠ j → k₂ ≠ j → x k₁ = x k₂ → k₁ = k₂)
    (hx_range : ∀ k : Fin N, k ≠ j → 0 < x k ∧ x k < L) :
    nParticleLatticeSummand m₀ κ L β₀ (orderingAmp μ (explicitAN μ (rapidityStep κ L)))
        n (Function.update x j L) t a σ =
      nParticleLatticeSummand m₀ κ L β₀ (orderingAmp μ (explicitAN μ (rapidityStep κ L)))
        (Function.update n (σ⁻¹ j) (n (σ⁻¹ j) - 1)) (Function.update x j 0) t a σ := by
  let p := rapidityStep κ L
  have hp : 0 < p := rapidityStep_pos hκ hL
  let xL := Function.update x j L; let x0 := Function.update x j 0
  have hxL_inj : Function.Injective xL := by
    intro k₁ k₂ h
    by_cases h1 : k₁ = j <;> by_cases h2 : k₂ = j
    · exact h1.trans h2.symm
    · exfalso; dsimp [xL] at h
      rw [h1, Function.update_self, Function.update_of_ne h2] at h
      exact (hx_range k₂ h2).2.ne h.symm
    · exfalso; dsimp [xL] at h
      rw [h2, Function.update_self, Function.update_of_ne h1] at h
      exact (hx_range k₁ h1).2.ne h
    · dsimp [xL] at h; rw [Function.update_of_ne h1, Function.update_of_ne h2] at h
      exact hx_inj k₁ k₂ h1 h2 h
  obtain ⟨PL, hPL_sm⟩ := exists_strictMono_of_injective hxL_inj
  have hN : 0 < N := Fin.pos j
  let last : Fin N := ⟨N - 1, Nat.sub_lt hN one_pos⟩
  have hPL_last : PL last = j := by
    by_contra hne
    have hmlt : PL.symm j < last := lt_of_le_of_ne
      (Fin.le_def.mpr (by have := (PL.symm j).isLt; dsimp [last]; omega))
      (fun h ↦ hne (by rw [← h, PL.apply_symm_apply]))
    have hlt := hPL_sm hmlt
    dsimp [Function.comp_apply, xL] at hlt
    rw [PL.apply_symm_apply, Function.update_self, Function.update_of_ne hne] at hlt
    exact not_lt_of_gt (hx_range (PL last) hne).2 hlt
  let P0 := PL * cycleLastToFirst N
  have hP0_sm : StrictMono (x0 ∘ P0) := by
    intro a b hab
    have hP00 : P0 ⟨0, hN⟩ = j := by
      change PL (cycleLastToFirst N ⟨0, hN⟩) = j
      rw [cycleLastToFirst_zero hN]; exact hPL_last
    have hP0ne : ∀ u : Fin N, 0 < u.1 → P0 u ≠ j := by
      intro u hu h
      have h' := congrArg Fin.val (P0.injective (h.trans hP00.symm))
      dsimp at h'; omega
    rcases Nat.eq_zero_or_pos a.1 with ha0 | hap
    · have ha_eq : a = ⟨0, hN⟩ := Fin.ext ha0
      have hbp : 0 < b.1 := ha0 ▸ hab
      dsimp only [Function.comp_apply, x0]
      rw [ha_eq, hP00, Function.update_self, Function.update_of_ne (hP0ne b hbp)]
      exact (hx_range (P0 b) (hP0ne b hbp)).1
    · have hbp : 0 < b.1 := hap.trans hab
      dsimp only [Function.comp_apply, x0]
      rw [Function.update_of_ne (hP0ne a hap), Function.update_of_ne (hP0ne b hbp),
        ← Function.update_of_ne (hP0ne a hap) L x, ← Function.update_of_ne (hP0ne b hbp) L x]
      apply hPL_sm
      rw [cycleLastToFirst_succ hap, cycleLastToFirst_succ hbp]
      exact Fin.mk_lt_mk.mpr (by omega)
  let m := σ⁻¹ j
  let n' := Function.update n m (n m - 1)
  let βn : Fin N → ℝ := fun k ↦ β₀ k + p * (n k : ℝ)
  let βn' : Fin N → ℝ := fun k ↦ β₀ k + p * (n' k : ℝ)
  have hβ_shift : βn' = shiftCoord p m βn := by
    ext k; dsimp only [βn', βn, n', shiftCoord]
    by_cases hk : k = m
    · subst hk; rw [Function.update_self, Function.update_self]; push_cast; ring
    · rw [Function.update_of_ne hk, Function.update_of_ne hk]
  have hspin : (∏ k : Fin N, hatSpinor m₀ κ (βn k) (xL (σ k)) t (a (σ k))) =
      ∏ k : Fin N, hatSpinor m₀ κ (βn' k) (x0 (σ k)) t (a (σ k)) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    by_cases hk : k = m
    · subst hk
      have hsk : σ (σ⁻¹ j) = j := σ.apply_symm_apply j
      have hL0 : xL j = x0 j + L := by
        dsimp [xL, x0]; rw [Function.update_self, Function.update_self, zero_add]
      rw [hsk, hL0, hatSpinor_winding_step, hβ_shift, shiftCoord_def, Function.update_self]
    · have hsk : σ k ≠ j := fun h ↦ hk (σ.injective (h.trans (σ.apply_symm_apply j).symm))
      have hx_eq : xL (σ k) = x0 (σ k) := by
        dsimp [xL, x0]; rw [Function.update_of_ne hsk, Function.update_of_ne hsk]
      rw [hx_eq, hβ_shift, shiftCoord_def, Function.update_of_ne hk]
  let A : Equiv.Perm (Fin N) → (Fin N → ℝ) → ℂ := orderingAmp μ (explicitAN μ p)
  have hQL : (σ⁻¹ * PL) last = m := by simp [m, hPL_last]
  have hseam := orderingAmp_seam_rel hμ₀ hμπ (explicitAN μ p) p m (σ⁻¹ * PL) hQL βn
  have hamp : A (σ⁻¹ * PL) βn = A (σ⁻¹ * P0) βn' := by
    change orderingAmp μ (explicitAN μ p) (σ⁻¹ * PL) βn =
      orderingAmp μ (explicitAN μ p) (σ⁻¹ * P0) βn'
    rw [hβ_shift, show σ⁻¹ * P0 = (σ⁻¹ * PL) * cycleLastToFirst N by simp [P0, mul_assoc],
      hseam.1, hseam.2, explicitAN_solves_transport hμ₀ hμπ hp m βn, transportK_def]
    set otherProd :=
      ∏ pr ∈ (permInversions (σ⁻¹ * PL)).filter (fun pr ↦ pr.1 ≠ m ∧ pr.2 ≠ m),
        scalarSMatrix μ ((βn pr.1 - βn pr.2 : ℝ) : ℂ)
    set pLt :=
      ∏ k ∈ Finset.univ.filter (· < m), scalarSMatrix μ ((βn m - βn k - p : ℝ) : ℂ)
    set pGt :=
      ∏ k ∈ Finset.univ.filter (m < ·), scalarSMatrix μ ((βn m - βn k : ℝ) : ℂ)
    have hprod_ne : pLt ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ scalarSMatrix_ne_zero_real hμ₀ hμπ _
    rw [Finset.prod_inv_distrib]
    change otherProd * pGt * explicitAN μ p βn =
      otherProd * pLt⁻¹ * (pLt * pGt * explicitAN μ p βn)
    rw [mul_assoc otherProd pLt⁻¹, ← mul_assoc pLt⁻¹ (pLt * pGt), ← mul_assoc pLt⁻¹ pLt pGt,
      inv_mul_cancel₀ hprod_ne, one_mul]
    ring
  rw [nParticleLatticeSummand_def, nParticleLatticeSummand_def]
  change ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      (∏ k : Fin N, hatSpinor m₀ κ (βn k) (xL (σ k)) t (a (σ k))) *
      (∑ Q : Equiv.Perm (Fin N), A Q βn * orderingIndicator Q (xL ∘ σ)) =
    ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      (∏ k : Fin N, hatSpinor m₀ κ (βn' k) (x0 (σ k)) t (a (σ k))) *
      (∑ Q : Equiv.Perm (Fin N), A Q βn' * orderingIndicator Q (x0 ∘ σ))
  rw [sum_orderingIndicator_eq A βn hPL_sm σ, sum_orderingIndicator_eq A βn' hP0_sm σ,
    hspin, hamp]

private lemma sum_Icc_sub_one (M : ℕ) (f : ℤ → ℂ) :
    (∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f (n - 1)) =
      (∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f n) + (f (-(M : ℤ) - 1) - f (M : ℤ)) := by
  have hmap :
      (∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f (n - 1)) =
        ∑ m ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).map (Equiv.subRight (1 : ℤ)).toEmbedding, f m := by
    rw [Finset.sum_map]; rfl
  have him :
      (Finset.Icc (-(M : ℤ)) (M : ℤ)).map (Equiv.subRight (1 : ℤ)).toEmbedding =
        Finset.Icc (-(M : ℤ) - 1) ((M : ℤ) - 1) := by
    ext m; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.subRight_apply, Finset.mem_Icc]
    exact ⟨fun ⟨_, _, _⟩ ↦ ⟨by omega, by omega⟩,
      fun ⟨_, _⟩ ↦ ⟨m + 1, ⟨by omega, by omega⟩, by omega⟩⟩
  have hL :
      Finset.Icc (-(M : ℤ) - 1) ((M : ℤ) - 1) =
        insert (-(M : ℤ) - 1) (Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1)) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotL : -(M : ℤ) - 1 ∉ Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1) := by
    simp only [Finset.mem_Icc]; omega
  have hR :
      Finset.Icc (-(M : ℤ)) (M : ℤ) =
        insert (M : ℤ) (Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1)) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotR : (M : ℤ) ∉ Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1) := by
    simp only [Finset.mem_Icc]; omega
  rw [hmap, him, hL, Finset.sum_insert hnotL, hR, Finset.sum_insert hnotR]
  ring

private lemma sum_piFinset_Icc_eq {N : ℕ} (M : ℕ) (m : Fin N) (f : (Fin N → ℤ) → ℂ) :
    (∑ n ∈ Fintype.piFinset (fun _ : Fin N ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)), f n) =
      ∑ n₀ ∈ Fintype.piFinset
          (Function.update (fun _ : Fin N ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)) m {(0 : ℤ)}),
        ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f (Function.update n₀ m k) := by
  let s : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun n _ ↦ (Function.update n m 0, n m))
    (fun p _ ↦ Function.update p.1 m p.2) ?_ ?_ ?_ ?_
    (fun n _ ↦ by dsimp only; congr 1; ext i; by_cases hi : i = m <;> simp [hi])
  · intro n hn
    rw [Finset.mem_product, Fintype.mem_piFinset]
    have hn' := Fintype.mem_piFinset.mp hn
    refine ⟨fun i ↦ ?_, hn' m⟩
    dsimp only
    by_cases hi : i = m
    · subst hi; rw [Function.update_self, Function.update_self]; exact Finset.mem_singleton_self 0
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]; exact hn' i
  · intro p hp
    rw [Finset.mem_product, Fintype.mem_piFinset] at hp
    rw [Fintype.mem_piFinset]
    intro i
    by_cases hi : i = m
    · subst hi; rw [Function.update_self]; exact hp.2
    · have hpi := hp.1 i
      rw [Function.update_of_ne hi] at hpi ⊢; exact hpi
  · intro n _
    ext i; by_cases hi : i = m <;> simp [hi]
  · intro p hp
    rw [Finset.mem_product, Fintype.mem_piFinset] at hp
    have hpm : p.1 m = 0 := by
      have hm := hp.1 m
      rwa [Function.update_self, Finset.mem_singleton] at hm
    ext i
    · by_cases hi : i = m
      · subst hi; simp [hpm]
      · simp [hi]
    · simp

private lemma sum_piFinset_Icc_update_sub_one {N : ℕ} (M : ℕ) (m : Fin N)
    (f : (Fin N → ℤ) → ℂ) :
    (∑ n ∈ Fintype.piFinset (fun _ : Fin N ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)),
      f (Function.update n m (n m - 1))) =
      (∑ n ∈ Fintype.piFinset (fun _ : Fin N ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)), f n) +
        ∑ n₀ ∈ Fintype.piFinset
            (Function.update (fun _ : Fin N ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)) m {(0 : ℤ)}),
          (f (Function.update n₀ m (-(M : ℤ) - 1)) - f (Function.update n₀ m (M : ℤ))) := by
  rw [sum_piFinset_Icc_eq M m (fun n ↦ f (Function.update n m (n m - 1))),
    sum_piFinset_Icc_eq M m f]
  have hcongr :
      (∑ n₀ ∈ Fintype.piFinset
          (Function.update (fun _ : Fin N ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)) m {(0 : ℤ)}),
        ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          f (Function.update (Function.update n₀ m k) m (Function.update n₀ m k m - 1))) =
      ∑ n₀ ∈ Fintype.piFinset
          (Function.update (fun _ : Fin N ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)) m {(0 : ℤ)}),
        ((∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f (Function.update n₀ m k)) +
          (f (Function.update n₀ m (-(M : ℤ) - 1)) - f (Function.update n₀ m (M : ℤ)))) := by
    refine Finset.sum_congr rfl fun n₀ _ ↦ ?_
    have hrew :
        (∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          f (Function.update (Function.update n₀ m k) m (Function.update n₀ m k m - 1))) =
        ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f (Function.update n₀ m (k - 1)) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [Function.update_self, Function.update_idem]
    rw [hrew, sum_Icc_sub_one M (fun k ↦ f (Function.update n₀ m k))]
  rw [hcongr, Finset.sum_add_distrib]

/-- Finite-cutoff seam identity for the $N$-particle rapidity-lattice state
over $[-M, M]^N$ under $x_j = L \leftrightarrow x_j = 0$, exposing the exact boundary slice
differences at $n_{\sigma^{-1}(j)} = -M - 1$ and $M$. -/
theorem nParticleLatticeTerm_sum_Icc_seam {N : ℕ} {μ m₀ κ L : ℝ} (hμ₀ : 0 < μ)
    (hμπ : μ < Real.pi) (hκ : 0 < κ) (hL : 0 < L) (j : Fin N) (β₀ : Fin N → ℝ)
    (M : ℕ) (x : Fin N → ℝ) (t : ℝ) (a : Fin N → SpinorComp)
    (hx_inj : ∀ k₁ k₂ : Fin N, k₁ ≠ j → k₂ ≠ j → x k₁ = x k₂ → k₁ = k₂)
    (hx_range : ∀ k : Fin N, k ≠ j → 0 < x k ∧ x k < L) :
    (∑ n ∈ Fintype.piFinset (fun _ : Fin N ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)),
      nParticleLatticeTerm m₀ κ L β₀
        (orderingAmp μ (explicitAN μ (rapidityStep κ L))) n (Function.update x j L) t a) =
      (∑ n ∈ Fintype.piFinset (fun _ : Fin N ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)),
        nParticleLatticeTerm m₀ κ L β₀
          (orderingAmp μ (explicitAN μ (rapidityStep κ L))) n (Function.update x j 0) t a) +
      ∑ σ : Equiv.Perm (Fin N),
        ∑ n₀ ∈ Fintype.piFinset
            (Function.update (fun _ : Fin N ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)) (σ⁻¹ j) {(0 : ℤ)}),
          (nParticleLatticeSummand m₀ κ L β₀
              (orderingAmp μ (explicitAN μ (rapidityStep κ L)))
              (Function.update n₀ (σ⁻¹ j) (-(M : ℤ) - 1)) (Function.update x j 0) t a σ -
            nParticleLatticeSummand m₀ κ L β₀
              (orderingAmp μ (explicitAN μ (rapidityStep κ L)))
              (Function.update n₀ (σ⁻¹ j) (M : ℤ)) (Function.update x j 0) t a σ) := by
  let A : Equiv.Perm (Fin N) → (Fin N → ℝ) → ℂ :=
    orderingAmp μ (explicitAN μ (rapidityStep κ L))
  have hL_eq :
      (∑ n ∈ Fintype.piFinset (fun _ : Fin N ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)),
        nParticleLatticeTerm m₀ κ L β₀ A n (Function.update x j L) t a) =
      ∑ σ : Equiv.Perm (Fin N),
        ∑ n ∈ Fintype.piFinset (fun _ : Fin N ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)),
          nParticleLatticeSummand m₀ κ L β₀ A
            (Function.update n (σ⁻¹ j) (n (σ⁻¹ j) - 1)) (Function.update x j 0) t a σ := by
    rw [Finset.sum_congr rfl fun n _ ↦ nParticleLatticeTerm_eq_sum_summand m₀ κ L β₀ A n _ t a,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    exact nParticleLatticeSummand_seam_eq hμ₀ hμπ hκ hL j β₀ n x t a σ hx_inj hx_range
  have h0_eq :
      (∑ n ∈ Fintype.piFinset (fun _ : Fin N ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)),
        nParticleLatticeTerm m₀ κ L β₀ A n (Function.update x j 0) t a) =
      ∑ σ : Equiv.Perm (Fin N),
        ∑ n ∈ Fintype.piFinset (fun _ : Fin N ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)),
          nParticleLatticeSummand m₀ κ L β₀ A n (Function.update x j 0) t a σ := by
    rw [Finset.sum_congr rfl fun n _ ↦ nParticleLatticeTerm_eq_sum_summand m₀ κ L β₀ A n _ t a,
      Finset.sum_comm]
  rw [hL_eq, h0_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  exact sum_piFinset_Icc_update_sub_one M (σ⁻¹ j)
    (fun n ↦ nParticleLatticeSummand m₀ κ L β₀ A n (Function.update x j 0) t a σ)

/-- Unit modulus $\lvert A_N(\boldsymbol\beta)\rvert = 1$ for real rapidities,
$0 < \mu < \pi$, and $p > 0$. -/
theorem norm_explicitAN {N : ℕ} {μ p : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi) (hp : 0 < p)
    (β : Fin N → ℝ) :
    ‖explicitAN μ p β‖ = 1 := by
  rw [explicitAN_def, norm_prod]
  exact Finset.prod_eq_one fun u _ ↦ norm_phiP hμ₀ hμπ hp (β u.1 - β u.2)

/-- Unit modulus $\lvert A_Q(\boldsymbol\beta)\rvert = 1$ for the ordering-sector amplitudes built
from `explicitAN`. -/
theorem norm_orderingAmp_explicitAN {N : ℕ} {μ p : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi)
    (hp : 0 < p) (Q : Equiv.Perm (Fin N)) (β : Fin N → ℝ) :
    ‖orderingAmp μ (explicitAN μ p) Q β‖ = 1 := by
  rw [orderingAmp_def, norm_mul, norm_prod, norm_explicitAN hμ₀ hμπ hp, mul_one]
  exact Finset.prod_eq_one fun pr _ ↦ norm_scalarSMatrix_real hμ₀ hμπ _

/-- Analytically damped $(\sigma, \boldsymbol n)$ summand of the $N$-particle rapidity-lattice
state built from `dampedHatSpinor κ z` ($\mathrm{Re}\, z > 0$). -/
noncomputable def dampedNParticleLatticeSummand {N : ℕ} (κ L : ℝ) (z : ℂ) (β₀ : Fin N → ℝ)
    (A : Equiv.Perm (Fin N) → (Fin N → ℝ) → ℂ) (n : Fin N → ℤ) (x : Fin N → ℝ)
    (t : ℝ) (a : Fin N → SpinorComp) (σ : Equiv.Perm (Fin N)) : ℂ :=
  ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    (∏ k : Fin N,
      dampedHatSpinor κ z (β₀ k + rapidityStep κ L * (n k : ℝ)) (x (σ k)) t (a (σ k))) *
    (∑ Q : Equiv.Perm (Fin N),
      A Q (fun k ↦ β₀ k + rapidityStep κ L * (n k : ℝ)) * orderingIndicator Q (x ∘ σ))

theorem dampedNParticleLatticeSummand_def {N : ℕ} (κ L : ℝ) (z : ℂ) (β₀ : Fin N → ℝ)
    (A : Equiv.Perm (Fin N) → (Fin N → ℝ) → ℂ) (n : Fin N → ℤ) (x : Fin N → ℝ)
    (t : ℝ) (a : Fin N → SpinorComp) (σ : Equiv.Perm (Fin N)) :
    dampedNParticleLatticeSummand κ L z β₀ A n x t a σ =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (∏ k : Fin N,
          dampedHatSpinor κ z (β₀ k + rapidityStep κ L * (n k : ℝ)) (x (σ k)) t (a (σ k))) *
        (∑ Q : Equiv.Perm (Fin N),
          A Q (fun k ↦ β₀ k + rapidityStep κ L * (n k : ℝ)) *
            orderingIndicator Q (x ∘ σ)) := by rfl

/-- Analytically damped lattice term of the $N$-particle rapidity-lattice state. -/
noncomputable def dampedNParticleLatticeTerm {N : ℕ} (κ L : ℝ) (z : ℂ) (β₀ : Fin N → ℝ)
    (A : Equiv.Perm (Fin N) → (Fin N → ℝ) → ℂ) (n : Fin N → ℤ) (x : Fin N → ℝ)
    (t : ℝ) (a : Fin N → SpinorComp) : ℂ :=
  ∑ σ : Equiv.Perm (Fin N), dampedNParticleLatticeSummand κ L z β₀ A n x t a σ

theorem dampedNParticleLatticeTerm_def {N : ℕ} (κ L : ℝ) (z : ℂ) (β₀ : Fin N → ℝ)
    (A : Equiv.Perm (Fin N) → (Fin N → ℝ) → ℂ) (n : Fin N → ℤ) (x : Fin N → ℝ)
    (t : ℝ) (a : Fin N → SpinorComp) :
    dampedNParticleLatticeTerm κ L z β₀ A n x t a =
      ∑ σ : Equiv.Perm (Fin N), dampedNParticleLatticeSummand κ L z β₀ A n x t a σ := by rfl

/-- Boundary evaluation of `dampedNParticleLatticeTerm` at $z = \mathrm{i} m_b(t) / \kappa$,
recovering `nParticleLatticeTerm` identically. -/
theorem dampedNParticleLatticeTerm_at_realTime {N : ℕ} (m₀ κ L : ℝ) (β₀ : Fin N → ℝ)
    (A : Equiv.Perm (Fin N) → (Fin N → ℝ) → ℂ) (n : Fin N → ℤ) (x : Fin N → ℝ)
    (t : ℝ) (a : Fin N → SpinorComp) :
    dampedNParticleLatticeTerm κ L (Complex.I * (expMass m₀ κ t : ℂ) / (κ : ℂ)) β₀ A n x t a =
      nParticleLatticeTerm m₀ κ L β₀ A n x t a := by
  rw [dampedNParticleLatticeTerm_def, nParticleLatticeTerm_eq_sum_summand]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [dampedNParticleLatticeSummand_def, nParticleLatticeSummand_def]
  congr 2
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  exact dampedHatSpinor_at_realTime m₀ κ _ _ t _

/-- Unconditional $\mathbb{Z}^N$ summability of each $\sigma$-block
`dampedNParticleLatticeSummand` for $0 < \mu < \pi$, $0 < \kappa$, $0 < L$, and
$\mathrm{Re}\, z > 0$. -/
theorem dampedNParticleLatticeSummand_summable {N : ℕ} {μ κ L : ℝ} (hμ₀ : 0 < μ)
    (hμπ : μ < Real.pi) (hκ : 0 < κ) (hL : 0 < L) {z : ℂ} (hz : 0 < z.re)
    (β₀ : Fin N → ℝ) (x : Fin N → ℝ) (t : ℝ) (a : Fin N → SpinorComp)
    (σ : Equiv.Perm (Fin N)) :
    Summable fun n : Fin N → ℤ ↦
      dampedNParticleLatticeSummand κ L z β₀
        (orderingAmp μ (explicitAN μ (rapidityStep κ L))) n x t a σ := by
  have hp : 0 < rapidityStep κ L := rapidityStep_pos hκ hL
  have hpi :
      Summable fun n : Fin N → ℤ ↦
        ∏ k : Fin N, ‖dampedHatSpinor κ z (β₀ k + rapidityStep κ L * (n k : ℝ))
          (x (σ k)) t (a (σ k))‖ :=
    Summable.prod_pi_of_nonneg
      (fun k ↦ summable_norm_dampedHatSpinor_lattice κ hz hp.ne' (β₀ k) (x (σ k)) t (a (σ k)))
      (fun _ _ ↦ norm_nonneg _)
  let C : ℝ := (Fintype.card (Equiv.Perm (Fin N)) : ℝ)
  refine Summable.of_norm_bounded (hpi.mul_right C) fun n ↦ ?_
  have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hsum_le :
      ‖∑ Q : Equiv.Perm (Fin N),
          orderingAmp μ (explicitAN μ (rapidityStep κ L)) Q
              (fun k ↦ β₀ k + rapidityStep κ L * (n k : ℝ)) *
            orderingIndicator Q (x ∘ σ)‖ ≤ C := by
    calc ‖∑ Q : Equiv.Perm (Fin N),
            orderingAmp μ (explicitAN μ (rapidityStep κ L)) Q
                (fun k ↦ β₀ k + rapidityStep κ L * (n k : ℝ)) *
              orderingIndicator Q (x ∘ σ)‖
        ≤ ∑ Q : Equiv.Perm (Fin N),
            ‖orderingAmp μ (explicitAN μ (rapidityStep κ L)) Q
                (fun k ↦ β₀ k + rapidityStep κ L * (n k : ℝ)) *
              orderingIndicator Q (x ∘ σ)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Equiv.Perm (Fin N), (1 : ℝ) := by
          refine Finset.sum_le_sum fun Q _ ↦ ?_
          rw [norm_mul, norm_orderingAmp_explicitAN hμ₀ hμπ hp, one_mul]
          rcases orderingIndicator_eq_zero_or_one Q (x ∘ σ) with h0 | h1
          · rw [h0, norm_zero]; exact zero_le_one
          · rw [h1, norm_one]
      _ = C := by simp [C]
  rw [dampedNParticleLatticeSummand_def, norm_mul, norm_mul, hsign, one_mul, norm_prod]
  exact mul_le_mul_of_nonneg_left hsum_le (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

/-- Unconditional $\mathbb{Z}^N$ summability of `dampedNParticleLatticeTerm` for
$0 < \mu < \pi$, $0 < \kappa$, $0 < L$, and $\mathrm{Re}\, z > 0$. -/
theorem dampedNParticleLatticeTerm_summable {N : ℕ} {μ κ L : ℝ} (hμ₀ : 0 < μ)
    (hμπ : μ < Real.pi) (hκ : 0 < κ) (hL : 0 < L) {z : ℂ} (hz : 0 < z.re)
    (β₀ : Fin N → ℝ) (x : Fin N → ℝ) (t : ℝ) (a : Fin N → SpinorComp) :
    Summable fun n : Fin N → ℤ ↦
      dampedNParticleLatticeTerm κ L z β₀
        (orderingAmp μ (explicitAN μ (rapidityStep κ L))) n x t a :=
  summable_sum fun σ _ ↦
    dampedNParticleLatticeSummand_summable hμ₀ hμπ hκ hL hz β₀ x t a σ

/-- Seam shift of each $(\sigma, \boldsymbol n)$ summand of the analytically damped
$N$-particle rapidity-lattice state under $x_j = L \leftrightarrow x_j = 0$. -/
theorem dampedNParticleLatticeSummand_seam_eq {N : ℕ} {μ κ L : ℝ} (hμ₀ : 0 < μ)
    (hμπ : μ < Real.pi) (hκ : 0 < κ) (hL : 0 < L) {z : ℂ} (j : Fin N) (β₀ : Fin N → ℝ)
    (n : Fin N → ℤ) (x : Fin N → ℝ) (t : ℝ) (a : Fin N → SpinorComp)
    (σ : Equiv.Perm (Fin N))
    (hx_inj : ∀ k₁ k₂ : Fin N, k₁ ≠ j → k₂ ≠ j → x k₁ = x k₂ → k₁ = k₂)
    (hx_range : ∀ k : Fin N, k ≠ j → 0 < x k ∧ x k < L) :
    dampedNParticleLatticeSummand κ L z β₀
        (orderingAmp μ (explicitAN μ (rapidityStep κ L)))
        n (Function.update x j L) t a σ =
      dampedNParticleLatticeSummand κ L z β₀
        (orderingAmp μ (explicitAN μ (rapidityStep κ L)))
        (Function.update n (σ⁻¹ j) (n (σ⁻¹ j) - 1)) (Function.update x j 0) t a σ := by
  let p := rapidityStep κ L
  have hp : 0 < p := rapidityStep_pos hκ hL
  let xL := Function.update x j L; let x0 := Function.update x j 0
  have hxL_inj : Function.Injective xL := by
    intro k₁ k₂ h
    by_cases h1 : k₁ = j <;> by_cases h2 : k₂ = j
    · exact h1.trans h2.symm
    · exfalso; dsimp [xL] at h
      rw [h1, Function.update_self, Function.update_of_ne h2] at h
      exact (hx_range k₂ h2).2.ne h.symm
    · exfalso; dsimp [xL] at h
      rw [h2, Function.update_self, Function.update_of_ne h1] at h
      exact (hx_range k₁ h1).2.ne h
    · dsimp [xL] at h; rw [Function.update_of_ne h1, Function.update_of_ne h2] at h
      exact hx_inj k₁ k₂ h1 h2 h
  obtain ⟨PL, hPL_sm⟩ := exists_strictMono_of_injective hxL_inj
  have hN : 0 < N := Fin.pos j
  let last : Fin N := ⟨N - 1, Nat.sub_lt hN one_pos⟩
  have hPL_last : PL last = j := by
    by_contra hne
    have hmlt : PL.symm j < last := lt_of_le_of_ne
      (Fin.le_def.mpr (by have := (PL.symm j).isLt; dsimp [last]; omega))
      (fun h ↦ hne (by rw [← h, PL.apply_symm_apply]))
    have hlt := hPL_sm hmlt
    dsimp [Function.comp_apply, xL] at hlt
    rw [PL.apply_symm_apply, Function.update_self, Function.update_of_ne hne] at hlt
    exact not_lt_of_gt (hx_range (PL last) hne).2 hlt
  let P0 := PL * cycleLastToFirst N
  have hP0_sm : StrictMono (x0 ∘ P0) := by
    intro a b hab
    have hP00 : P0 ⟨0, hN⟩ = j := by
      change PL (cycleLastToFirst N ⟨0, hN⟩) = j
      rw [cycleLastToFirst_zero hN]; exact hPL_last
    have hP0ne : ∀ u : Fin N, 0 < u.1 → P0 u ≠ j := by
      intro u hu h
      have h' := congrArg Fin.val (P0.injective (h.trans hP00.symm))
      dsimp at h'; omega
    rcases Nat.eq_zero_or_pos a.1 with ha0 | hap
    · have ha_eq : a = ⟨0, hN⟩ := Fin.ext ha0
      have hbp : 0 < b.1 := ha0 ▸ hab
      dsimp only [Function.comp_apply, x0]
      rw [ha_eq, hP00, Function.update_self, Function.update_of_ne (hP0ne b hbp)]
      exact (hx_range (P0 b) (hP0ne b hbp)).1
    · have hbp : 0 < b.1 := hap.trans hab
      dsimp only [Function.comp_apply, x0]
      rw [Function.update_of_ne (hP0ne a hap), Function.update_of_ne (hP0ne b hbp),
        ← Function.update_of_ne (hP0ne a hap) L x, ← Function.update_of_ne (hP0ne b hbp) L x]
      apply hPL_sm
      rw [cycleLastToFirst_succ hap, cycleLastToFirst_succ hbp]
      exact Fin.mk_lt_mk.mpr (by omega)
  let m := σ⁻¹ j
  let n' := Function.update n m (n m - 1)
  let βn : Fin N → ℝ := fun k ↦ β₀ k + p * (n k : ℝ)
  let βn' : Fin N → ℝ := fun k ↦ β₀ k + p * (n' k : ℝ)
  have hβ_shift : βn' = shiftCoord p m βn := by
    ext k; dsimp only [βn', βn, n', shiftCoord]
    by_cases hk : k = m
    · subst hk; rw [Function.update_self, Function.update_self]; push_cast; ring
    · rw [Function.update_of_ne hk, Function.update_of_ne hk]
  have hspin : (∏ k : Fin N, dampedHatSpinor κ z (βn k) (xL (σ k)) t (a (σ k))) =
      ∏ k : Fin N, dampedHatSpinor κ z (βn' k) (x0 (σ k)) t (a (σ k)) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    by_cases hk : k = m
    · subst hk
      have hsk : σ (σ⁻¹ j) = j := σ.apply_symm_apply j
      have hL0 : xL j = x0 j + L := by
        dsimp [xL, x0]; rw [Function.update_self, Function.update_self, zero_add]
      rw [hsk, hL0, dampedHatSpinor_winding, hβ_shift, shiftCoord_def, Function.update_self]
    · have hsk : σ k ≠ j := fun h ↦ hk (σ.injective (h.trans (σ.apply_symm_apply j).symm))
      have hx_eq : xL (σ k) = x0 (σ k) := by
        dsimp [xL, x0]; rw [Function.update_of_ne hsk, Function.update_of_ne hsk]
      rw [hx_eq, hβ_shift, shiftCoord_def, Function.update_of_ne hk]
  let A : Equiv.Perm (Fin N) → (Fin N → ℝ) → ℂ := orderingAmp μ (explicitAN μ p)
  have hQL : (σ⁻¹ * PL) last = m := by simp [m, hPL_last]
  have hseam := orderingAmp_seam_rel hμ₀ hμπ (explicitAN μ p) p m (σ⁻¹ * PL) hQL βn
  have hamp : A (σ⁻¹ * PL) βn = A (σ⁻¹ * P0) βn' := by
    change orderingAmp μ (explicitAN μ p) (σ⁻¹ * PL) βn =
      orderingAmp μ (explicitAN μ p) (σ⁻¹ * P0) βn'
    rw [hβ_shift, show σ⁻¹ * P0 = (σ⁻¹ * PL) * cycleLastToFirst N by simp [P0, mul_assoc],
      hseam.1, hseam.2, explicitAN_solves_transport hμ₀ hμπ hp m βn, transportK_def]
    set otherProd :=
      ∏ pr ∈ (permInversions (σ⁻¹ * PL)).filter (fun pr ↦ pr.1 ≠ m ∧ pr.2 ≠ m),
        scalarSMatrix μ ((βn pr.1 - βn pr.2 : ℝ) : ℂ)
    set pLt :=
      ∏ k ∈ Finset.univ.filter (· < m), scalarSMatrix μ ((βn m - βn k - p : ℝ) : ℂ)
    set pGt :=
      ∏ k ∈ Finset.univ.filter (m < ·), scalarSMatrix μ ((βn m - βn k : ℝ) : ℂ)
    have hprod_ne : pLt ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ scalarSMatrix_ne_zero_real hμ₀ hμπ _
    rw [Finset.prod_inv_distrib]
    change otherProd * pGt * explicitAN μ p βn =
      otherProd * pLt⁻¹ * (pLt * pGt * explicitAN μ p βn)
    rw [mul_assoc otherProd pLt⁻¹, ← mul_assoc pLt⁻¹ (pLt * pGt), ← mul_assoc pLt⁻¹ pLt pGt,
      inv_mul_cancel₀ hprod_ne, one_mul]
    ring
  rw [dampedNParticleLatticeSummand_def, dampedNParticleLatticeSummand_def]
  change ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      (∏ k : Fin N, dampedHatSpinor κ z (βn k) (xL (σ k)) t (a (σ k))) *
      (∑ Q : Equiv.Perm (Fin N), A Q βn * orderingIndicator Q (xL ∘ σ)) =
    ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      (∏ k : Fin N, dampedHatSpinor κ z (βn' k) (x0 (σ k)) t (a (σ k))) *
      (∑ Q : Equiv.Perm (Fin N), A Q βn' * orderingIndicator Q (x0 ∘ σ))
  rw [sum_orderingIndicator_eq A βn hPL_sm σ, sum_orderingIndicator_eq A βn' hP0_sm σ,
    hspin, hamp]

/-- Unconditional convergent seam invariance of the analytically damped $N$-particle
rapidity-lattice `tsum` under $x_j = L \leftrightarrow x_j = 0$ for
$0 < \mu < \pi$, $0 < \kappa$, $0 < L$, and $\mathrm{Re}\, z > 0$. -/
theorem dampedNParticleLatticeTerm_tsum_seam {N : ℕ} {μ κ L : ℝ} (hμ₀ : 0 < μ)
    (hμπ : μ < Real.pi) (hκ : 0 < κ) (hL : 0 < L) {z : ℂ} (hz : 0 < z.re)
    (j : Fin N) (β₀ : Fin N → ℝ) (x : Fin N → ℝ) (t : ℝ) (a : Fin N → SpinorComp)
    (hx_inj : ∀ k₁ k₂ : Fin N, k₁ ≠ j → k₂ ≠ j → x k₁ = x k₂ → k₁ = k₂)
    (hx_range : ∀ k : Fin N, k ≠ j → 0 < x k ∧ x k < L) :
    (∑' n : Fin N → ℤ, dampedNParticleLatticeTerm κ L z β₀
        (orderingAmp μ (explicitAN μ (rapidityStep κ L))) n (Function.update x j L) t a) =
      ∑' n : Fin N → ℤ, dampedNParticleLatticeTerm κ L z β₀
        (orderingAmp μ (explicitAN μ (rapidityStep κ L))) n (Function.update x j 0) t a := by
  let A : Equiv.Perm (Fin N) → (Fin N → ℝ) → ℂ :=
    orderingAmp μ (explicitAN μ (rapidityStep κ L))
  let e : Equiv.Perm (Fin N) → (Fin N → ℤ) ≃ (Fin N → ℤ) := fun σ ↦
    { toFun := fun n ↦ Function.update n (σ⁻¹ j) (n (σ⁻¹ j) - 1)
      invFun := fun n ↦ Function.update n (σ⁻¹ j) (n (σ⁻¹ j) + 1)
      left_inv := fun n ↦ by ext k; by_cases hk : k = σ⁻¹ j <;> simp [hk]
      right_inv := fun n ↦ by ext k; by_cases hk : k = σ⁻¹ j <;> simp [hk] }
  have hsum0 : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))),
      Summable (fun n : Fin N → ℤ ↦
        dampedNParticleLatticeSummand κ L z β₀ A n (Function.update x j 0) t a σ) := fun σ _ ↦
    dampedNParticleLatticeSummand_summable hμ₀ hμπ hκ hL hz β₀ (Function.update x j 0) t a σ
  have hsumL : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))),
      Summable (fun n : Fin N → ℤ ↦
        dampedNParticleLatticeSummand κ L z β₀ A n (Function.update x j L) t a σ) := fun σ _ ↦
    dampedNParticleLatticeSummand_summable hμ₀ hμπ hκ hL hz β₀ (Function.update x j L) t a σ
  have hL_eq :
      (∑' n : Fin N → ℤ, dampedNParticleLatticeTerm κ L z β₀ A n (Function.update x j L) t a) =
        ∑' n : Fin N → ℤ, ∑ σ : Equiv.Perm (Fin N),
          dampedNParticleLatticeSummand κ L z β₀ A n (Function.update x j L) t a σ :=
    tsum_congr fun n ↦ dampedNParticleLatticeTerm_def κ L z β₀ A n _ t a
  have h0_eq :
      (∑' n : Fin N → ℤ, dampedNParticleLatticeTerm κ L z β₀ A n (Function.update x j 0) t a) =
        ∑' n : Fin N → ℤ, ∑ σ : Equiv.Perm (Fin N),
          dampedNParticleLatticeSummand κ L z β₀ A n (Function.update x j 0) t a σ :=
    tsum_congr fun n ↦ dampedNParticleLatticeTerm_def κ L z β₀ A n _ t a
  rw [hL_eq, h0_eq, Summable.tsum_finsetSum hsumL, Summable.tsum_finsetSum hsum0]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hcongr : (fun n : Fin N → ℤ ↦
        dampedNParticleLatticeSummand κ L z β₀ A n (Function.update x j L) t a σ) =
      fun n ↦ dampedNParticleLatticeSummand κ L z β₀ A (e σ n) (Function.update x j 0) t a σ :=
    funext fun n ↦ dampedNParticleLatticeSummand_seam_eq hμ₀ hμπ hκ hL j β₀ n x t a σ
      hx_inj hx_range
  rw [hcongr]
  exact (e σ).tsum_eq
    (fun n ↦ dampedNParticleLatticeSummand κ L z β₀ A n (Function.update x j 0) t a σ)

end Papers.arxiv_2610_29998
