module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarou Jin, Yanyong Hong, "Solvability and
   nilpotency of transposed Novikov-Poisson algebras", arXiv:2607.00323,
   https://arxiv.org/abs/2607.00323. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_00323/README.md.
-/

public import Papers.arxiv_2607_00323.SolvabilityNilpotency

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Chief Factors, Left-Plus-Right Nilpotency, and Left Nilpotency (Section 3.14–3.17)

Formalization of Lemma 3.15, Theorem 3.16, and Corollary 3.17 of *Solvability and nilpotency of
transposed Novikov-Poisson algebras* (`arXiv:2607.00323`,
`Jin-Hong-3-7-1-Final.tex`), proved under standard Lean axioms:

1. **Chief-factor annihilation under one-sided nilpotency** (Lemma 3.15):
   - `Dialgebra.IsChiefFactor.mulSubmodule_top_le_of_isLeftNilpotent`: for a left-nilpotent
     transposed Novikov–Poisson algebra `P` and a chief factor `B / C`,
     `P ⋆ B + P ⋄ B ≤ C`.
   - `Dialgebra.IsChiefFactor.mulSubmodule_le_top_of_isRightNilpotent`: for a right-nilpotent
     transposed Novikov–Poisson algebra `P` and a chief factor `B / C`,
     `B ⋆ P + B ⋄ P ≤ C`.
2. **Nilpotency from left and right nilpotency** (Theorem 3.16):
   - `TransposedNovikovPoisson.isNilpotent_of_isLeftNilpotent_of_isRightNilpotent`: every
     finite-dimensional left- and right-nilpotent transposed Novikov–Poisson algebra over a field of
     characteristic `≠ 2` is nilpotent, constructed via a chief series
     (`Dialgebra.exists_chiefSeries`) and the nilpotent ideal flag characterization
     (`Dialgebra.dialgebra_nil_tfae`).
3. **Nilpotency from left nilpotency** (Corollary 3.17):
   - `TransposedNovikovPoisson.isNilpotent_of_isLeftNilpotent`: every finite-dimensional
     left-nilpotent transposed Novikov–Poisson algebra over a field of characteristic `≠ 2` is
     nilpotent.

## Main declarations

- `Papers.arxiv_2607_00323.Dialgebra.IsChiefFactor.mulSubmodule_top_le_of_isLeftNilpotent`,
  `Papers.arxiv_2607_00323.Dialgebra.IsChiefFactor.mulSubmodule_le_top_of_isRightNilpotent`
- `Papers.arxiv_2607_00323.TransposedNovikovPoisson.`
  `isNilpotent_of_isLeftNilpotent_of_isRightNilpotent`,
  `Papers.arxiv_2607_00323.TransposedNovikovPoisson.isNilpotent_of_isLeftNilpotent`

## Source correspondence

- `Jin-Hong-3-7-1-Final.tex` (compiled body, Section 3, 3.15–3.17):
  - Lemma 3.15:
    `Dialgebra.IsChiefFactor.mulSubmodule_top_le_of_isLeftNilpotent`,
    `Dialgebra.IsChiefFactor.mulSubmodule_le_top_of_isRightNilpotent`.
  - Theorem 3.16:
    `TransposedNovikovPoisson.isNilpotent_of_isLeftNilpotent_of_isRightNilpotent`.
  - Corollary 3.17: `TransposedNovikovPoisson.isNilpotent_of_isLeftNilpotent`.

## Formalization Notes

None for the declarations in this module.
-/

@[expose] public section

namespace Papers.arxiv_2607_00323

open scoped Dialgebra

/-! ### 1. Chief-factor annihilation under left or right nilpotency (Lemma 3.15) -/

namespace Dialgebra

section ChiefFactorNilpotency
variable {R P : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup P] [Module R P]
  [Dialgebra R P] [TransposedNovikovPoisson R P]

/-- **Lemma 3.15** (left-nilpotent part): if `P` is a left-nilpotent
transposed Novikov–Poisson algebra over a commutative ring with `2` invertible and `B / C` is a
chief factor of `P`, then `P ⋆ B + P ⋄ B ≤ C`. -/
theorem IsChiefFactor.mulSubmodule_top_le_of_isLeftNilpotent {C B : Submodule R P}
    (hchief : IsChiefFactor R C B) (hl : IsLeftNilpotent R P ⊤) :
    mulSubmodule R ⊤ B ≤ C := by
  let I := mulSubmodule R ⊤ B ⊔ C
  have hIideal : IsIdeal R I := IsIdeal.sup R ((isIdeal_top R).mulSubmodule hchief.2.1) hchief.1
  have hCI : C ≤ I := le_sup_right
  have hIB : I ≤ B := sup_le (mulSubmodule_le_iff.mpr fun y _ b hb ↦
    ⟨(hchief.2.1 b hb y).2.1, (hchief.2.1 b hb y).2.2.2⟩) hchief.2.2.1.le
  rcases hchief.2.2.2 I hIideal hCI hIB with hIC | hIB_eq
  · exact le_sup_left.trans hIC.le
  · exfalso
    have hpow : ∀ k : ℕ, 1 ≤ k → B ≤ leftPower R P ⊤ k ⊔ C := fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      clear hk
      induction m with
      | zero =>
        rw [Nat.zero_add, leftPower_one]
        exact le_sup_of_le_left le_top
      | succ m ih =>
        rw [← hIB_eq, leftPower_succ R P ⊤ (by omega)]
        refine sup_le (mulSubmodule_le_iff.mpr fun y _ b hb ↦ ?_) le_sup_right
        rcases Submodule.mem_sup.mp (ih hb) with ⟨u, hu, c, hc, rfl⟩
        rw [dotMul_add, circMul_add]
        exact ⟨Submodule.add_mem_sup (dotMul_mem_mulSubmodule Submodule.mem_top hu)
            (hchief.1 c hc y).2.1,
          Submodule.add_mem_sup (circMul_mem_mulSubmodule Submodule.mem_top hu)
            (hchief.1 c hc y).2.2.2⟩
    rcases hl with ⟨k, hk, hkbot⟩
    have hBC : B ≤ C := by
      have hle := hpow k hk
      rwa [hkbot, bot_sup_eq] at hle
    exact hchief.2.2.1.not_ge hBC

/-- **Lemma 3.15** (right-nilpotent part): if `P` is a right-nilpotent
transposed Novikov–Poisson algebra over a commutative ring with `2` invertible and `B / C` is a
chief factor of `P`, then `B ⋆ P + B ⋄ P ≤ C`. -/
theorem IsChiefFactor.mulSubmodule_le_top_of_isRightNilpotent {C B : Submodule R P}
    (hchief : IsChiefFactor R C B) (hr : IsRightNilpotent R P ⊤) :
    mulSubmodule R B ⊤ ≤ C := by
  let I := mulSubmodule R B ⊤ ⊔ C
  have hIideal : IsIdeal R I := IsIdeal.sup R (hchief.2.1.mulSubmodule (isIdeal_top R)) hchief.1
  have hCI : C ≤ I := le_sup_right
  have hIB : I ≤ B := sup_le (mulSubmodule_le_iff.mpr fun b hb y _ ↦
    ⟨(hchief.2.1 b hb y).1, (hchief.2.1 b hb y).2.2.1⟩) hchief.2.2.1.le
  rcases hchief.2.2.2 I hIideal hCI hIB with hIC | hIB_eq
  · exact le_sup_left.trans hIC.le
  · exfalso
    have hpow : ∀ k : ℕ, 1 ≤ k → B ≤ rightPower R P ⊤ k ⊔ C := fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      clear hk
      induction m with
      | zero =>
        rw [Nat.zero_add, rightPower_one]
        exact le_sup_of_le_left le_top
      | succ m ih =>
        rw [← hIB_eq, rightPower_succ R P ⊤ (by omega)]
        refine sup_le (mulSubmodule_le_iff.mpr fun b hb y _ ↦ ?_) le_sup_right
        rcases Submodule.mem_sup.mp (ih hb) with ⟨u, hu, c, hc, rfl⟩
        rw [add_dotMul, add_circMul]
        exact ⟨Submodule.add_mem_sup (dotMul_mem_mulSubmodule hu Submodule.mem_top)
            (hchief.1 c hc y).1,
          Submodule.add_mem_sup (circMul_mem_mulSubmodule hu Submodule.mem_top)
            (hchief.1 c hc y).2.2.1⟩
    rcases hr with ⟨k, hk, hkbot⟩
    have hBC : B ≤ C := by
      have hle := hpow k hk
      rwa [hkbot, bot_sup_eq] at hle
    exact hchief.2.2.1.not_ge hBC

end ChiefFactorNilpotency

end Dialgebra

/-! ### 2. Nilpotency from left and right nilpotency (Theorem 3.16 & Corollary 3.17) -/

namespace TransposedNovikovPoisson

section LeftAndRightNilpotent
variable {K P : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup P] [Module K P]
  [Dialgebra K P] [TransposedNovikovPoisson K P] [FiniteDimensional K P]

omit [Invertible (2 : K)] [TransposedNovikovPoisson K P] in
private theorem finrank_chiefFactor_step {C B : Submodule K P}
    (hchief : Dialgebra.IsChiefFactor K C B)
    (hPB : Dialgebra.mulSubmodule K ⊤ B ≤ C)
    (hBP : Dialgebra.mulSubmodule K B ⊤ ≤ C) :
    Module.finrank K B = Module.finrank K C + 1 := by
  have hnotle : ¬ ∀ x ∈ B, x ∈ C := hchief.2.2.1.not_ge
  push Not at hnotle
  rcases hnotle with ⟨v, hvB, hvC⟩
  let J : Submodule K P := C ⊔ Submodule.span K {v}
  have hJideal : Dialgebra.IsIdeal K J := by
    intro z hz y
    rcases Submodule.mem_sup.mp hz with ⟨c, hc, w, hw, rfl⟩
    rcases Submodule.mem_span_singleton.mp hw with ⟨a, rfl⟩
    have hcI := hchief.1 c hc y
    have hvy1 : v ⋆[K] y ∈ C :=
      ((Dialgebra.mulSubmodule_le_iff.mp hBP) v hvB y Submodule.mem_top).1
    have hyw1 : y ⋆[K] v ∈ C :=
      ((Dialgebra.mulSubmodule_le_iff.mp hPB) y Submodule.mem_top v hvB).1
    have hvy2 : v ⋄[K] y ∈ C :=
      ((Dialgebra.mulSubmodule_le_iff.mp hBP) v hvB y Submodule.mem_top).2
    have hyw2 : y ⋄[K] v ∈ C :=
      ((Dialgebra.mulSubmodule_le_iff.mp hPB) y Submodule.mem_top v hvB).2
    rw [Dialgebra.add_dotMul, Dialgebra.dotMul_add, Dialgebra.add_circMul, Dialgebra.circMul_add,
      Dialgebra.smul_dotMul, Dialgebra.dotMul_smul, Dialgebra.smul_circMul,
      Dialgebra.circMul_smul]
    exact ⟨Submodule.mem_sup_left (C.add_mem hcI.1 (C.smul_mem a hvy1)),
      Submodule.mem_sup_left (C.add_mem hcI.2.1 (C.smul_mem a hyw1)),
      Submodule.mem_sup_left (C.add_mem hcI.2.2.1 (C.smul_mem a hvy2)),
      Submodule.mem_sup_left (C.add_mem hcI.2.2.2 (C.smul_mem a hyw2))⟩
  have hCJ : C ≤ J := le_sup_left
  have hJB : J ≤ B := sup_le hchief.2.2.1.le ((Submodule.span_singleton_le_iff_mem v B).mpr hvB)
  have hJC_ne : J ≠ C := fun hJC ↦ hvC (hJC ▸ Submodule.mem_sup_right (Submodule.subset_span rfl))
  rcases hchief.2.2.2 J hJideal hCJ hJB with hEq | hEq
  · exact absurd hEq hJC_ne
  · rw [← hEq, Submodule.finrank_sup_span_singleton hvC]

/-- **Theorem 3.16**: if a finite-dimensional transposed Novikov–Poisson
algebra over a field of characteristic `≠ 2` is both left nilpotent and right nilpotent, then it
is nilpotent. -/
theorem isNilpotent_of_isLeftNilpotent_of_isRightNilpotent
    (hl : Dialgebra.IsLeftNilpotent K P ⊤) (hr : Dialgebra.IsRightNilpotent K P ⊤) :
    Dialgebra.IsNilpotent K P ⊤ := by
  rcases Dialgebra.exists_chiefSeries (P := P) (Dialgebra.isIdeal_bot K) (Dialgebra.isIdeal_top K)
    bot_le with ⟨cs⟩
  have hstep_mul : ∀ i : Fin cs.length,
      Dialgebra.mulSubmodule K ⊤ (cs.term i.succ) ≤ cs.term i.castSucc ∧
      Dialgebra.mulSubmodule K (cs.term i.succ) ⊤ ≤ cs.term i.castSucc := fun i ↦
    ⟨(cs.step_chief i).mulSubmodule_top_le_of_isLeftNilpotent hl,
     (cs.step_chief i).mulSubmodule_le_top_of_isRightNilpotent hr⟩
  have hrank : ∀ i : Fin (cs.length + 1), Module.finrank K (cs.term i) = i.val := by
    intro i
    rcases i with ⟨k, hk⟩
    induction k with
    | zero =>
      change Module.finrank K (cs.term 0) = 0
      rw [cs.term_zero, finrank_bot]
    | succ k ih =>
      let idx : Fin cs.length := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      have hsucc : (⟨k + 1, hk⟩ : Fin (cs.length + 1)) = idx.succ := rfl
      have hcast : idx.castSucc = (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin (cs.length + 1)) := rfl
      rw [hsucc, finrank_chiefFactor_step (cs.step_chief idx)
        (hstep_mul idx).1 (hstep_mul idx).2, hcast, ih (Nat.lt_of_succ_lt hk)]
      rfl
  have hlen : cs.length = Module.finrank K P := by
    have hlast := hrank (Fin.last cs.length)
    rw [cs.term_last, finrank_top, Fin.val_last] at hlast
    exact hlast.symm
  let e : Fin (Module.finrank K P + 1) ≃ Fin (cs.length + 1) :=
    finCongr (by omega)
  have hflag : Dialgebra.HasNilpotentIdealFlag K P := by
    refine ⟨fun i ↦ cs.term (e i), ?_, ?_, fun i ↦ cs.isIdeal (e i), fun i ↦ ?_, fun i ↦ ?_⟩
    · dsimp only
      have he0 : e 0 = 0 := Fin.ext rfl
      rw [he0, cs.term_zero]
    · dsimp only
      have helast : e (Fin.last (Module.finrank K P)) = Fin.last cs.length := by
        ext; simp [e, hlen]
      rw [helast, cs.term_last]
    · dsimp only
      rw [hrank (e i)]
      simp [e]
    · dsimp only
      let idx : Fin cs.length := ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hlen.symm⟩
      have hcast : e i.castSucc = idx.castSucc := Fin.ext rfl
      have hsucc : e i.succ = idx.succ := Fin.ext rfl
      rw [hcast, hsucc]
      exact ⟨(cs.step_chief idx).2.2.1, (hstep_mul idx).1, (hstep_mul idx).2⟩
  exact ((Dialgebra.dialgebra_nil_tfae K P).out 4 1).mp hflag

/-- **Corollary 3.17**: every finite-dimensional left-nilpotent transposed Novikov–Poisson algebra
over a field of characteristic `≠ 2` is nilpotent. -/
theorem isNilpotent_of_isLeftNilpotent (hl : Dialgebra.IsLeftNilpotent K P ⊤) :
    Dialgebra.IsNilpotent K P ⊤ := by
  have hsol : Dialgebra.IsSolvable K P ⊤ :=
    hl.isSolvable K P (Dialgebra.isIdeal_top_isSubalgebra K)
  have hr : Dialgebra.IsRightNilpotent K P ⊤ :=
    ((rightNilpotent_nilpotentSquare_solvable_tfae K P).out 3 1).mp hsol
  exact isNilpotent_of_isLeftNilpotent_of_isRightNilpotent hl hr

end LeftAndRightNilpotent

end TransposedNovikovPoisson

end Papers.arxiv_2607_00323
