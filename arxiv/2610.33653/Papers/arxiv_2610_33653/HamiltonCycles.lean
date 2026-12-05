module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Javaheri, "A new arrangement
   inequality (revised and extended version)", arXiv:2610.33653 (v1),
   https://arxiv.org/abs/2610.33653. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2610_33653.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Directed Hamiltonian Cycle Covers of the Complete Digraph

This module formalizes Lemma 6.2 (`\label{lem:hamilton}`) of `arXiv:2610.33653v1`:
- For every $n \ge 2$ with $n \ne 4, 6$, there exist $n - 1$ cyclic orders of $\mathrm{Fin}\, n$
  in which every ordered pair $(i, j)$ with $i \ne j$ appears as a pair of consecutive elements
  exactly once ($\Lambda = 1$).
- For $n = 6$, there exist $10$ cyclic orders of $\mathrm{Fin}\, 6$ in which every ordered
  pair $(i, j)$ with $i \ne j$ appears as a pair of consecutive elements exactly twice
  ($\Lambda = 2$).
- For $n \in \{4, 6\}$, no family of $n - 1$ cyclic orders covers every ordered pair once.

## Main declarations

- `Papers.«arxiv-2610.33653».IsDirectedCycleCover`: uniform directed-arc covering predicate of
  multiplicity $\Lambda$ for a family of cyclic orders `Fin m → Equiv.Perm (Fin n)`.
- `Papers.«arxiv-2610.33653».exists_directedCycleCover_two`: $n = 2, m = 1, \Lambda = 1$.
- `Papers.«arxiv-2610.33653».exists_directedCycleCover_six`: $n = 6, m = 10, \Lambda = 2$.
- `Papers.«arxiv-2610.33653».not_exists_directedCycleCover_four_one`,
  `Papers.«arxiv-2610.33653».not_exists_directedCycleCover_six_one`: non-existence of $(n-1)$-cycle
  decompositions for $n = 4$ and $n = 6$.
- `Papers.«arxiv-2610.33653».exists_directedCycleCover_odd`: Walecki decomposition for all odd
  $n = 2r + 1 \ge 3$ ($m = n - 1, \Lambda = 1$).
- `Papers.«arxiv-2610.33653».exists_directedCycleCover_eight`: explicit $7$-cycle decomposition
  for $n = 8$ ($m = 7, \Lambda = 1$).

## Source correspondence

From `arrangement_revised.tex` (`arXiv:2610.33653v1`):
- Section 6 (`\label{lem:hamilton}`): `IsDirectedCycleCover`, `exists_directedCycleCover_two`,
  `exists_directedCycleCover_six`, `not_exists_directedCycleCover_four_one`,
  `not_exists_directedCycleCover_six_one`, `exists_directedCycleCover_odd`,
  `exists_directedCycleCover_eight` (completed for even $n \ge 10$ and unified in `lem_hamilton`
  in `TillsonDecomposition.lean`).

-/

@[expose] public section

namespace Papers.arxiv_2610_33653

/-- A family `π : Fin m → Equiv.Perm (Fin n)` of cyclic orders of `Fin n` is a directed cycle
cover of multiplicity `Λ` if every ordered pair `(i, j)` of distinct vertices appears as a
consecutive pair `(π k t, π k (cycNext t))` exactly `Λ` times across `(k, t) : Fin m × Fin n`. -/
def IsDirectedCycleCover (n m Λ : ℕ) (π : Fin m → Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, i ≠ j →
    (Finset.univ.filter fun p : Fin m × Fin n ↦
      π p.1 p.2 = i ∧ π p.1 (cycNext p.2) = j).card = Λ

/-- Right-inverse criterion for `IsDirectedCycleCover n m 1 π` when `m * n = n * (n - 1)`:
if `g` maps every off-diagonal pair `(i, j)` (`i ≠ j`) to an index `(k, t)` whose consecutive arc
is `(i, j)`, then `π` covers every off-diagonal pair exactly once. -/
lemma isDirectedCycleCover_one_of_rightInv {n m : ℕ} (hn : 2 ≤ n)
    (hcard : m * n = n * (n - 1)) (π : Fin m → Equiv.Perm (Fin n))
    (g : ∀ i j : Fin n, i ≠ j → Fin m × Fin n)
    (hg : ∀ (i j : Fin n) (hij : i ≠ j),
      π (g i j hij).1 (g i j hij).2 = i ∧ π (g i j hij).1 (cycNext (g i j hij).2) = j) :
    IsDirectedCycleCover n m 1 π := by
  let Off := {p : Fin n × Fin n // p.1 ≠ p.2}
  have hcyc_ne : ∀ t : Fin n, cycNext t ≠ t := by
    intro t h
    have hv := congrArg Fin.val h
    simp only [cycNext_val] at hv
    by_cases ht : t.val + 1 < n
    · rw [Nat.mod_eq_of_lt ht] at hv; omega
    · have : t.val = n - 1 := by omega
      rw [this, show n - 1 + 1 = n by omega, Nat.mod_self] at hv; omega
  let f : Fin m × Fin n → Off := fun p ↦
    ⟨(π p.1 p.2, π p.1 (cycNext p.2)), fun h ↦ hcyc_ne p.2 ((π p.1).injective h.symm)⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨i, j⟩, hij⟩
    refine ⟨g i j hij, Subtype.ext ?_⟩
    exact Prod.ext (hg i j hij).1 (hg i j hij).2
  have hcard_eq : Fintype.card (Fin m × Fin n) = Fintype.card Off := by
    simp only [Fintype.card_prod, Fintype.card_fin, Off, Fintype.card_subtype_compl]
    have hdiag : Fintype.card {p : Fin n × Fin n // p.1 = p.2} = n := by
      refine (Fintype.card_congr
        { toFun := fun p ↦ p.1.1
          invFun := fun i ↦ ⟨(i, i), rfl⟩
          left_inv := fun ⟨⟨a, b⟩, (hab : a = b)⟩ ↦ by subst hab; rfl
          right_inv := fun _ ↦ rfl }).trans (Fintype.card_fin n)
    rw [hdiag, hcard]
    have : n * n - n = n * (n - 1) := (Nat.mul_sub_one n n).symm
    omega
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard_eq⟩
  intro i j hij
  rw [Finset.card_eq_one]
  obtain ⟨p₀, hp₀⟩ := hbij.2 ⟨(i, j), hij⟩
  refine ⟨p₀, Finset.ext fun p ↦ ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    apply hbij.1
    rw [hp₀]
    exact Subtype.ext (Prod.ext h1 h2)
  · rintro rfl
    have hval := congrArg Subtype.val hp₀
    exact ⟨congrArg Prod.fst hval, congrArg Prod.snd hval⟩

/-- Case `n = 2`: the single cyclic order `(0, 1)` covers both arcs `(0, 1)` and `(1, 0)` once. -/
theorem exists_directedCycleCover_two :
    ∃ π : Fin 1 → Equiv.Perm (Fin 2), IsDirectedCycleCover 2 1 1 π := by
  refine ⟨fun _ ↦ Equiv.refl (Fin 2), ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-! ### Explicit `n = 6` cover of multiplicity 2 and non-existence for `n = 4, 6` -/

private def sixCycleRaw : Fin 10 → Fin 6 → Fin 6
  | 0 => ![0, 1, 2, 3, 4, 5]
  | 1 => ![0, 5, 4, 3, 2, 1]
  | 2 => ![0, 1, 2, 3, 5, 4]
  | 3 => ![0, 4, 5, 3, 2, 1]
  | 4 => ![0, 2, 4, 1, 3, 5]
  | 5 => ![0, 5, 3, 1, 4, 2]
  | 6 => ![0, 2, 5, 1, 4, 3]
  | 7 => ![0, 3, 4, 1, 5, 2]
  | 8 => ![0, 3, 1, 5, 2, 4]
  | 9 => ![0, 4, 2, 5, 1, 3]

private lemma sixCycleRaw_bijective (k : Fin 10) : Function.Bijective (sixCycleRaw k) := by
  fin_cases k <;> decide

private noncomputable def sixCyclePerm (k : Fin 10) : Equiv.Perm (Fin 6) :=
  Equiv.ofBijective (sixCycleRaw k) (sixCycleRaw_bijective k)

/-- Case `n = 6`: the $10$ directed cycles obtained by traversing the $5$ Hamiltonian cycles of
Lemma 6.2 in both directions cover every ordered pair of distinct elements of `Fin 6` twice. -/
theorem exists_directedCycleCover_six :
    ∃ π : Fin 10 → Equiv.Perm (Fin 6), IsDirectedCycleCover 6 10 2 π := by
  refine ⟨sixCyclePerm, ?_⟩
  have hraw : ∀ i j : Fin 6, i ≠ j →
      (Finset.univ.filter fun p : Fin 10 × Fin 6 ↦
        sixCycleRaw p.1 p.2 = i ∧ sixCycleRaw p.1 (cycNext p.2) = j).card = 2 := by
    decide
  intro i j hij
  rw [← hraw i j hij]
  congr 1

/-- Normalizing a directed cycle cover `π : Fin (n - 1) → Equiv.Perm (Fin n)` of multiplicity `1`
so that every cycle starts at `0` (`π' k 0 = 0`) and `π' k 1 = k + 1`. -/
private lemma exists_normalized_cover_one {m : ℕ} (π : Fin (m + 1) → Equiv.Perm (Fin (m + 2)))
    (hπ : IsDirectedCycleCover (m + 2) (m + 1) 1 π) :
    ∃ π' : Fin (m + 1) → Equiv.Perm (Fin (m + 2)),
      IsDirectedCycleCover (m + 2) (m + 1) 1 π' ∧
      (∀ k : Fin (m + 1), π' k 0 = 0) ∧
      (∀ k : Fin (m + 1), (π' k 1).val = k.val + 1) := by
  -- First shift each cycle `π k` so index `0` maps to `0`.
  have hshift_cyc : ∀ (s t : Fin (m + 2)),
      (cycShiftPerm (m + 2) ^ s.val) (cycNext t) =
        cycNext ((cycShiftPerm (m + 2) ^ s.val) t) := by
    intro ⟨sv, _⟩ t
    dsimp only
    induction sv with
    | zero => rfl
    | succ d ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
          cycShiftPerm_apply, cycShiftPerm_apply, ih (by omega)]
  let s₀ : Fin (m + 1) → Fin (m + 2) := fun k ↦ (π k).symm 0
  let ρ : Fin (m + 1) → Equiv.Perm (Fin (m + 2)) := fun k ↦
    (cycShiftPerm (m + 2) ^ (s₀ k).val).trans (π k)
  have hρ_zero : ∀ k, ρ k 0 = 0 := by
    intro k
    have hpow : ∀ d : ℕ, ((cycShiftPerm (m + 2) ^ d) 0).val = d % (m + 2) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, cycShiftPerm_apply, cycNext_val, ih,
            Nat.mod_add_mod]
    have h0 : (cycShiftPerm (m + 2) ^ (s₀ k).val) 0 = s₀ k := by
      apply Fin.ext
      rw [hpow, Nat.mod_eq_of_lt (s₀ k).isLt]
    simp [ρ, h0, s₀]
  have hρ_cov : IsDirectedCycleCover (m + 2) (m + 1) 1 ρ := by
    intro i j hij
    refine Eq.trans ?_ (hπ i j hij)
    refine Finset.card_bij (fun p _ ↦ (p.1, (cycShiftPerm (m + 2) ^ (s₀ p.1).val) p.2)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [ρ, Equiv.trans_apply]
      rw [← hshift_cyc]
      exact hp.2
    · intro p₁ _ p₂ _ h
      have hk : p₁.1 = p₂.1 := (Prod.mk.inj h).1
      have ht : (cycShiftPerm (m + 2) ^ (s₀ p₁.1).val) p₁.2 =
          (cycShiftPerm (m + 2) ^ (s₀ p₂.1).val) p₂.2 := (Prod.mk.inj h).2
      rw [hk] at ht
      exact Prod.ext hk ((cycShiftPerm (m + 2) ^ (s₀ p₂.1).val).injective ht)
    · intro q hq
      rw [Finset.mem_filter] at hq
      refine ⟨(q.1, (cycShiftPerm (m + 2) ^ (s₀ q.1).val).symm q.2), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp only [ρ, Equiv.trans_apply]
        rw [hshift_cyc, Equiv.apply_symm_apply]
        exact hq.2
      · ext <;> simp
  -- Next, the elements `ρ k 1` for `k : Fin (m + 1)` are `m + 1` distinct nonzero elements.
  have hρ_one_ne : ∀ k : Fin (m + 1), ρ k 1 ≠ 0 := by
    intro k h
    have := (ρ k).injective (h.trans (hρ_zero k).symm)
    exact absurd (congrArg Fin.val this) (by simp)
  have hρ_one_inj : Function.Injective (fun k : Fin (m + 1) ↦ ρ k 1) := by
    intro k₁ k₂ h
    have h1 := hρ_cov 0 (ρ k₁ 1) (hρ_one_ne k₁).symm
    rw [Finset.card_eq_one] at h1
    obtain ⟨p₀, hp₀⟩ := h1
    have hcyc0 : cycNext (0 : Fin (m + 2)) = 1 := Fin.ext (by simp [cycNext_val])
    have hm1 : (k₁, (0 : Fin (m + 2))) ∈ Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 2) ↦
        ρ p.1 p.2 = 0 ∧ ρ p.1 (cycNext p.2) = ρ k₁ 1) := by
      simp [hρ_zero, hcyc0]
    have hm2 : (k₂, (0 : Fin (m + 2))) ∈ Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 2) ↦
        ρ p.1 p.2 = 0 ∧ ρ p.1 (cycNext p.2) = ρ k₁ 1) := by
      simp [hρ_zero, hcyc0, h]
    rw [hp₀, Finset.mem_singleton] at hm1 hm2
    exact congrArg Prod.fst (hm1.trans hm2.symm)
  have hf_inj : Function.Injective (fun k : Fin (m + 1) ↦
      (⟨(ρ k 1).val - 1, by
        have h0 := hρ_one_ne k
        have hv : (ρ k 1).val ≠ 0 := fun hv0 ↦ h0 (Fin.ext hv0)
        omega⟩ : Fin (m + 1))) := by
    intro k₁ k₂ h
    dsimp only at h
    apply hρ_one_inj
    have hv : (ρ k₁ 1).val - 1 = (ρ k₂ 1).val - 1 := congrArg Fin.val h
    have h1 : 1 ≤ (ρ k₁ 1).val := Nat.one_le_iff_ne_zero.mpr fun hv0 ↦ hρ_one_ne k₁ (Fin.ext hv0)
    have h2 : 1 ≤ (ρ k₂ 1).val := Nat.one_le_iff_ne_zero.mpr fun hv0 ↦ hρ_one_ne k₂ (Fin.ext hv0)
    exact Fin.ext (by linarith [hv, Nat.sub_add_cancel h1, Nat.sub_add_cancel h2])
  let τ : Equiv.Perm (Fin (m + 1)) :=
    Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hf_inj, rfl⟩)
  refine ⟨fun k ↦ ρ (τ.symm k), ?_, fun k ↦ hρ_zero (τ.symm k), ?_⟩
  · intro i j hij
    refine Eq.trans ?_ (hρ_cov i j hij)
    refine Finset.card_bij (fun p _ ↦ (τ.symm p.1, p.2)) (fun p hp ↦ by simpa using hp)
      (fun p₁ _ p₂ _ h ↦ Prod.ext (τ.symm.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2)
      (fun q hq ↦ ⟨(τ q.1, q.2), by simpa using hq, by simp⟩)
  · intro k
    have hfk := τ.apply_symm_apply k
    simp only [τ, Equiv.ofBijective_apply] at hfk
    have hv : (ρ (τ.symm k) 1).val - 1 = k.val := congrArg Fin.val hfk
    have h0 : 1 ≤ (ρ (τ.symm k) 1).val :=
      Nat.one_le_iff_ne_zero.mpr fun hv0 ↦ hρ_one_ne (τ.symm k) (Fin.ext hv0)
    linarith [hv, Nat.sub_add_cancel h0]

/-- Non-existence of a decomposition of $K^*_4$ into $3$ directed Hamiltonian cycles. -/
theorem not_exists_directedCycleCover_four_one :
    ¬ ∃ π : Fin 3 → Equiv.Perm (Fin 4), IsDirectedCycleCover 4 3 1 π := by
  rintro ⟨π, hπ⟩
  obtain ⟨π', hcov, h0, h1⟩ := exists_normalized_cover_one π hπ
  have h10 : π' 0 1 = 1 := Fin.ext (by simpa using h1 0)
  have h11 : π' 1 1 = 2 := Fin.ext (by simpa using h1 1)
  have h12 : π' 2 1 = 3 := Fin.ext (by simpa using h1 2)
  let tbl : Fin 3 → Fin 4 → Fin 4 :=
    ![![0, 1, π' 0 2, π' 0 3], ![0, 2, π' 1 2, π' 1 3], ![0, 3, π' 2 2, π' 2 3]]
  have htbl : ∀ (k : Fin 3) (t : Fin 4), tbl k t = π' k t := by
    intro k t
    fin_cases k <;> fin_cases t <;> simp [tbl, h0 0, h0 1, h0 2, h10, h11, h12]
  have hbij : ∀ k : Fin 3, Function.Bijective (tbl k) := by
    intro k
    have hfun : tbl k = π' k := funext (htbl k)
    rw [hfun]
    exact (π' k).bijective
  have hno : ∀ a0 b0 a1 b1 a2 b2 : Fin 4,
      (∀ k : Fin 3, Function.Bijective (![![0, 1, a0, b0], ![0, 2, a1, b1], ![0, 3, a2, b2]] k)) →
      ¬ ∀ i j : Fin 4, i ≠ j →
        (Finset.univ.filter fun p : Fin 3 × Fin 4 ↦
          (![![0, 1, a0, b0], ![0, 2, a1, b1], ![0, 3, a2, b2]] p.1 p.2) = i ∧
          (![![0, 1, a0, b0], ![0, 2, a1, b1], ![0, 3, a2,
            b2]] p.1 (cycNext p.2)) = j).card = 1 := by
    decide
  refine hno (π' 0 2) (π' 0 3) (π' 1 2) (π' 1 3) (π' 2 2) (π' 2 3) hbij ?_
  intro i j hij
  have hc := hcov i j hij
  have htbl' : ∀ (k : Fin 3) (t : Fin 4),
      (![![0, 1, π' 0 2, π' 0 3], ![0, 2, π' 1 2, π' 1 3],
        ![0, 3, π' 2 2, π' 2 3]] : Fin 3 → Fin 4 → Fin 4) k t =
      π' k t := htbl
  convert hc using 2
  ext ⟨k, t⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, htbl']

/-- Boolean backtracking verifier proving no normalized 5-cycle cover of $K^*_6$ exists. -/
private def searchCover6 : Nat → List (Fin 6 × Fin 6) → Bool
  | 0, _ => true
  | rem + 1, used =>
      let v1 : Fin 6 := ⟨(5 - (rem + 1)) + 1, by omega⟩
      let remVerts : List (Fin 6) := ([1, 2, 3, 4, 5] : List (Fin 6)).filter (· ≠ v1)
      remVerts.any fun v2 ↦
        !(used.contains (v1, v2)) &&
        remVerts.any fun v3 ↦
          v3 ≠ v2 && !(used.contains (v2, v3)) &&
          remVerts.any fun v4 ↦
            v4 ≠ v2 && v4 ≠ v3 && !(used.contains (v3, v4)) &&
            remVerts.any fun v5 ↦
              v5 ≠ v2 && v5 ≠ v3 && v5 ≠ v4 &&
              !(used.contains (v4, v5)) && !(used.contains (v5, 0)) &&
              searchCover6 rem
                ((0, v1) :: (v1, v2) :: (v2, v3) :: (v3, v4) :: (v4, v5) :: (v5, 0) :: used)

private lemma searchCover6_false : searchCover6 5 [] = false := by decide

private lemma searchCover6_sound : ∀ (rem : ℕ) (used : List (Fin 6 × Fin 6))
    (π : Fin 5 → Equiv.Perm (Fin 6)),
    rem ≤ 5 →
    (∀ k : Fin 5, π k 0 = 0) →
    (∀ k : Fin 5, (π k 1).val = k.val + 1) →
    (∀ (k₁ k₂ : Fin 5) (t₁ t₂ : Fin 6), k₁ ≠ k₂ →
      (π k₁ t₁, π k₁ (cycNext t₁)) ≠ (π k₂ t₂, π k₂ (cycNext t₂))) →
    (∀ (k : Fin 5) (t : Fin 6), k.val < 5 - rem → (π k t, π k (cycNext t)) ∈ used) →
    (∀ (k : Fin 5) (t : Fin 6), 5 - rem ≤ k.val → (π k t, π k (cycNext t)) ∉ used) →
    searchCover6 rem used = true := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ _ _; simp [searchCover6]
  | succ rem ih =>
      intro used π hrem h0 h1 hdisj hin hout
      simp only [searchCover6, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not, and_assoc]
      let k : Fin 5 := ⟨5 - (rem + 1), by omega⟩
      have hk_val : k.val = 5 - (rem + 1) := rfl
      have hk1 : π k 1 = ⟨k.val + 1, by omega⟩ := Fin.ext (h1 k)
      have hne0 : ∀ t : Fin 6, t ≠ 0 → π k t ≠ 0 := fun t ht h ↦
        ht ((π k).injective (h.trans (h0 k).symm))
      have hne1 : ∀ t : Fin 6, t ≠ 1 → π k t ≠ ⟨k.val + 1, by omega⟩ := fun t ht h ↦
        ht ((π k).injective (h.trans hk1.symm))
      have hmem_rem : ∀ t : Fin 6, t ≠ 0 → t ≠ 1 →
          π k t ∈ ([1, 2, 3, 4, 5] : List (Fin 6)).filter (· ≠ ⟨k.val + 1, by omega⟩) := by
        intro t ht0 ht1
        rw [List.mem_filter]
        refine ⟨?_, decide_eq_true (hne1 t ht1)⟩
        have hv0 : (π k t).val ≠ 0 := fun hv ↦ hne0 t ht0 (Fin.ext hv)
        generalize hv : π k t = v at hv0 ⊢
        fin_cases v <;> simp at hv0 ⊢
      have harc_out : ∀ t : Fin 6, (π k t, π k (cycNext t)) ∉ used :=
        fun t ↦ hout k t (by omega)
      refine ⟨π k 2, hmem_rem 2 (by decide) (by decide), ?_,
        π k 3, hmem_rem 3 (by decide) (by decide), ?_, ?_,
        π k 4, hmem_rem 4 (by decide) (by decide), ?_, ?_, ?_,
        π k 5, hmem_rem 5 (by decide) (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have h := harc_out 1; rwa [hk1] at h
      · exact fun h ↦ absurd ((π k).injective h) (by decide)
      · exact harc_out 2
      · exact fun h ↦ absurd ((π k).injective h) (by decide)
      · exact fun h ↦ absurd ((π k).injective h) (by decide)
      · exact harc_out 3
      · exact fun h ↦ absurd ((π k).injective h) (by decide)
      · exact fun h ↦ absurd ((π k).injective h) (by decide)
      · exact fun h ↦ absurd ((π k).injective h) (by decide)
      · exact harc_out 4
      · have h := harc_out 5; rwa [show cycNext (5 : Fin 6) = 0 by decide, h0 k] at h
      · refine ih _ π (by omega) h0 h1 hdisj ?_ ?_
        · intro k' t' hk'
          simp only [List.mem_cons]
          by_cases hkk' : k' = k
          · subst hkk'
            fin_cases t'
            · left; exact Prod.ext (h0 k) hk1
            · right; left; exact Prod.ext hk1 rfl
            · right; right; left; rfl
            · right; right; right; left; rfl
            · right; right; right; right; left; rfl
            · right; right; right; right; right; left
              change (π k 5, π k (cycNext 5)) = (π k 5, 0)
              exact Prod.ext rfl (by rw [show cycNext (5 : Fin 6) = 0 by decide, h0 k])
          · right; right; right; right; right; right
            exact hin k' t' (by omega)
        · intro k' t' hk'
          simp only [List.mem_cons, not_or]
          have hne_k : k' ≠ k := fun h ↦ by subst h; omega
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hout k' t' (by omega)⟩
          · have hk1' : π k 1 = ⟨5 - (rem + 1) + 1, by omega⟩ := hk1
            intro h; exact hdisj k' k t' 0 hne_k (h.trans (Prod.ext (h0 k) hk1').symm)
          · have hk1' : ((π k) 1, (π k) (cycNext 1)) = (⟨5 - (rem + 1) + 1, by omega⟩, (π k) 2) :=
              Prod.ext hk1 rfl
            intro h; exact hdisj k' k t' 1 hne_k (h.trans hk1'.symm)
          · intro h; exact hdisj k' k t' 2 hne_k h
          · intro h; exact hdisj k' k t' 3 hne_k h
          · intro h; exact hdisj k' k t' 4 hne_k h
          · change ¬ ((π k' t', π k' (cycNext t')) = (π k 5, 0))
            have h5 : ((π k) 5, (π k) (cycNext 5)) = ((π k) 5, 0) :=
              Prod.ext rfl (by rw [show cycNext (5 : Fin 6) = 0 by decide, h0 k])
            intro h
            exact hdisj k' k t' 5 hne_k (h.trans h5.symm)

/-- Non-existence of a decomposition of $K^*_6$ into $5$ directed Hamiltonian cycles. -/
theorem not_exists_directedCycleCover_six_one :
    ¬ ∃ π : Fin 5 → Equiv.Perm (Fin 6), IsDirectedCycleCover 6 5 1 π := by
  rintro ⟨π, hπ⟩
  obtain ⟨π', hcov, h0, h1⟩ := exists_normalized_cover_one π hπ
  have hdisj : ∀ (k₁ k₂ : Fin 5) (t₁ t₂ : Fin 6), k₁ ≠ k₂ →
      (π' k₁ t₁, π' k₁ (cycNext t₁)) ≠ (π' k₂ t₂, π' k₂ (cycNext t₂)) := by
    intro k₁ k₂ t₁ t₂ hne heq
    have harc_ne : π' k₁ t₁ ≠ π' k₁ (cycNext t₁) := fun h ↦ by
      have := (π' k₁).injective h
      fin_cases t₁ <;> simp [cycNext_def] at this
    have hc := hcov (π' k₁ t₁) (π' k₁ (cycNext t₁)) harc_ne
    rw [Finset.card_eq_one] at hc
    obtain ⟨p₀, hp₀⟩ := hc
    have hm1 : (k₁, t₁) ∈ Finset.univ.filter (fun p : Fin 5 × Fin 6 ↦
        π' p.1 p.2 = π' k₁ t₁ ∧ π' p.1 (cycNext p.2) = π' k₁ (cycNext t₁)) := by simp
    have hm2 : (k₂, t₂) ∈ Finset.univ.filter (fun p : Fin 5 × Fin 6 ↦
        π' p.1 p.2 = π' k₁ t₁ ∧ π' p.1 (cycNext p.2) = π' k₁ (cycNext t₁)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(congrArg Prod.fst heq).symm, (congrArg Prod.snd heq).symm⟩
    rw [hp₀, Finset.mem_singleton] at hm1 hm2
    exact hne (congrArg Prod.fst (hm1.trans hm2.symm))
  have htrue := searchCover6_sound 5 [] π' (le_refl 5) h0 h1 hdisj
    (fun k _ hk ↦ by omega) (fun _ _ _ ↦ List.not_mem_nil)
  rw [searchCover6_false] at htrue
  exact Bool.false_ne_true htrue

/-! ### Walecki construction for all odd `n = 2r + 1 ≥ 3` -/

/-- Vertex map for the `k`-th undirected Walecki Hamiltonian cycle on `Fin (2 * r + 1)`:
`t = 0` maps to `2 * r` (infinity), `t = 2 * s + 1` maps to `(k + s) mod (2 * r)`, and
`t = 2 * s + 2` maps to `(k + 2 * r - 1 - s) mod (2 * r)`. -/
private def waleckiVertex (r : ℕ) (k : Fin r) (t : Fin (2 * r + 1)) : Fin (2 * r + 1) :=
  have hk := k.isLt; have ht := t.isLt
  if t.val = 0 then ⟨2 * r, by omega⟩
  else if t.val % 2 = 1 then
    let s := t.val / 2
    ⟨(k.val + s) % (2 * r), Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩
  else
    let s := t.val / 2 - 1
    ⟨(k.val + 2 * r - 1 - s) % (2 * r), Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩

private lemma mod_add_sub_cancel (k s m : ℕ) (hk : k < m) (hs : s < m) :
    ((k + s) % m + (m - k)) % m = s := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
    show k + s + (m - k) = m + s by omega,
    Nat.add_mod_left, Nat.mod_eq_of_lt hs]

private lemma waleckiVertex_injective (r : ℕ) (k : Fin r) :
    Function.Injective (waleckiVertex r k) := by
  intro t₁ t₂ h
  have hk := k.isLt; have ht1 := t₁.isLt; have ht2 := t₂.isLt
  have hv := congrArg Fin.val h
  simp only [waleckiVertex] at hv
  by_cases h01 : t₁.val = 0
  · simp only [h01, ↓reduceIte] at hv
    by_cases h02 : t₂.val = 0
    · exact Fin.ext (by omega)
    · simp only [h02, ↓reduceIte] at hv
      by_cases hp2 : t₂.val % 2 = 1
      · simp only [hp2, ↓reduceIte] at hv
        have hmod := Nat.mod_lt (k.val + t₂.val / 2) (show 0 < 2 * r by omega); omega
      · simp only [hp2, ↓reduceIte] at hv
        have hmod := Nat.mod_lt (k.val + 2 * r - 1 - (t₂.val / 2 - 1))
          (show 0 < 2 * r by omega); omega
  · simp only [h01, ↓reduceIte] at hv
    by_cases h02 : t₂.val = 0
    · simp only [h02, ↓reduceIte] at hv
      by_cases hp1 : t₁.val % 2 = 1
      · simp only [hp1, ↓reduceIte] at hv
        have hmod := Nat.mod_lt (k.val + t₁.val / 2) (show 0 < 2 * r by omega); omega
      · simp only [hp1, ↓reduceIte] at hv
        have hmod := Nat.mod_lt (k.val + 2 * r - 1 - (t₁.val / 2 - 1))
          (show 0 < 2 * r by omega); omega
    · simp only [h02, ↓reduceIte] at hv
      by_cases hp1 : t₁.val % 2 = 1
      · simp only [hp1, ↓reduceIte] at hv
        by_cases hp2 : t₂.val % 2 = 1
        · simp only [hp2, ↓reduceIte] at hv
          have hs1 : t₁.val / 2 < 2 * r := by omega
          have hs2 : t₂.val / 2 < 2 * r := by omega
          have heq := congrArg (fun x ↦ (x + (2 * r - k.val)) % (2 * r)) hv
          rw [mod_add_sub_cancel _ _ _ (by omega) hs1,
            mod_add_sub_cancel _ _ _ (by omega) hs2] at heq
          exact Fin.ext (by omega)
        · simp only [hp2, ↓reduceIte] at hv
          have hs1 : t₁.val / 2 < 2 * r := by omega
          have hs2 : 2 * r - 1 - (t₂.val / 2 - 1) < 2 * r := by omega
          have hv' : (k.val + t₁.val / 2) % (2 * r) =
              (k.val + (2 * r - 1 - (t₂.val / 2 - 1))) % (2 * r) := by
            convert hv using 2; omega
          have heq := congrArg (fun x ↦ (x + (2 * r - k.val)) % (2 * r)) hv'
          rw [mod_add_sub_cancel _ _ _ (by omega) hs1,
            mod_add_sub_cancel _ _ _ (by omega) hs2] at heq
          omega
      · simp only [hp1, ↓reduceIte] at hv
        by_cases hp2 : t₂.val % 2 = 1
        · simp only [hp2, ↓reduceIte] at hv
          have hs1 : 2 * r - 1 - (t₁.val / 2 - 1) < 2 * r := by omega
          have hs2 : t₂.val / 2 < 2 * r := by omega
          have hv' : (k.val + (2 * r - 1 - (t₁.val / 2 - 1))) % (2 * r) =
              (k.val + t₂.val / 2) % (2 * r) := by
            convert hv using 2; omega
          have heq := congrArg (fun x ↦ (x + (2 * r - k.val)) % (2 * r)) hv'
          rw [mod_add_sub_cancel _ _ _ (by omega) hs1,
            mod_add_sub_cancel _ _ _ (by omega) hs2] at heq
          omega
        · simp only [hp2, ↓reduceIte] at hv
          have hs1 : 2 * r - 1 - (t₁.val / 2 - 1) < 2 * r := by omega
          have hs2 : 2 * r - 1 - (t₂.val / 2 - 1) < 2 * r := by omega
          have hv' : (k.val + (2 * r - 1 - (t₁.val / 2 - 1))) % (2 * r) =
              (k.val + (2 * r - 1 - (t₂.val / 2 - 1))) % (2 * r) := by
            convert hv using 2 <;> omega
          have heq := congrArg (fun x ↦ (x + (2 * r - k.val)) % (2 * r)) hv'
          rw [mod_add_sub_cancel _ _ _ (by omega) hs1,
            mod_add_sub_cancel _ _ _ (by omega) hs2] at heq
          exact Fin.ext (by omega)

private noncomputable def waleckiBasePerm (r : ℕ) (k : Fin r) : Equiv.Perm (Fin (2 * r + 1)) :=
  Equiv.ofBijective (waleckiVertex r k)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨waleckiVertex_injective r k, rfl⟩)

/-- The `2 * r` directed Walecki cycles on `Fin (2 * r + 1)`: even index `2 * k` traverses
`waleckiBasePerm r k` forward (`t ↦ t`), odd index `2 * k + 1` reverses it (`t ↦ 2 * r - t`). -/
private noncomputable def waleckiDirPerm (r : ℕ) (c : Fin (2 * r)) : Equiv.Perm (Fin (2 * r + 1)) :=
  let k : Fin r := ⟨c.val / 2, Nat.div_lt_of_lt_mul c.isLt⟩
  if c.val % 2 = 0 then
    waleckiBasePerm r k
  else
    let rev : Equiv.Perm (Fin (2 * r + 1)) :=
      { toFun := fun t ↦ ⟨2 * r - t.val, by have := t.isLt; omega⟩
        invFun := fun t ↦ ⟨2 * r - t.val, by have := t.isLt; omega⟩
        left_inv := fun t ↦ Fin.ext (by have := t.isLt; simp; omega)
        right_inv := fun t ↦ Fin.ext (by have := t.isLt; simp; omega) }
    rev.trans (waleckiBasePerm r k)

private lemma waleckiDirPerm_even_val (r : ℕ) (c : Fin (2 * r)) (hc : c.val % 2 = 0)
    (t : Fin (2 * r + 1)) :
    (waleckiDirPerm r c t).val =
      (waleckiVertex r ⟨c.val / 2, Nat.div_lt_of_lt_mul c.isLt⟩ t).val := by
  simp [waleckiDirPerm, waleckiBasePerm, Equiv.ofBijective_apply, hc]

private lemma waleckiDirPerm_odd_val (r : ℕ) (c : Fin (2 * r)) (hc : c.val % 2 = 1)
    (t : Fin (2 * r + 1)) :
    (waleckiDirPerm r c t).val =
      (waleckiVertex r ⟨c.val / 2, Nat.div_lt_of_lt_mul c.isLt⟩
        ⟨2 * r - t.val, by have := t.isLt; omega⟩).val := by
  simp [waleckiDirPerm, waleckiBasePerm, Equiv.ofBijective_apply, hc]

/-- Explicit arc-covering right inverse for `waleckiDirPerm r` (`r ≥ 1`). -/
private def waleckiArcInv (r : ℕ) (hr : 1 ≤ r) (i j : Fin (2 * r + 1)) (hij : i ≠ j) :
    Fin (2 * r) × Fin (2 * r + 1) :=
  if hi : i.val = 2 * r then
    if hj : j.val < r then
      (⟨2 * j.val, by omega⟩, ⟨0, by omega⟩)
    else
      (⟨2 * (j.val - r) + 1, by omega⟩, ⟨2 * r, by omega⟩)
  else if hj : j.val = 2 * r then
    if hi_lt : i.val < r then
      (⟨2 * i.val + 1, by omega⟩, ⟨2 * r - 1, by omega⟩)
    else
      (⟨2 * (i.val - r), by omega⟩, ⟨2 * r, by omega⟩)
  else
    let d := (j.val + 2 * r - i.val) % (2 * r)
    have hd : d < 2 * r := Nat.mod_lt _ (by omega)
    if hd_odd : d % 2 = 1 then
      if hd1 : d = 1 then
        if hi_rev : i.val < r - 1 ∨ i.val = 2 * r - 1 then
          let k := (i.val + 1) % r
          have hk : k < r := Nat.mod_lt _ (by omega)
          (⟨2 * k + 1, by omega⟩, ⟨2 * r - 2, by omega⟩)
        else
          (⟨2 * (i.val + 1 - r), by omega⟩, ⟨2 * r - 1, by omega⟩)
      else if hd2r : d = 2 * r - 1 then
        if hi_lt : i.val < r then
          (⟨2 * i.val, by omega⟩, ⟨1, by omega⟩)
        else
          (⟨2 * (i.val - r) + 1, by omega⟩, ⟨0, by omega⟩)
      else
        let s := r - 1 - d / 2
        let q := (j.val + i.val + 1) / 2
        let k := q % r
        have hk : k < r := Nat.mod_lt _ (by omega)
        if hfwd_odd : (i.val < j.val ∧ r ≤ q) ∨ (j.val < i.val ∧ q < r) then
          (⟨2 * k, by omega⟩, ⟨2 * s + 1, by omega⟩)
        else
          (⟨2 * k + 1, by omega⟩, ⟨2 * s, by omega⟩)
    else
      let s := d / 2
      let q := (i.val + j.val) / 2
      let k := q % r
      have hk : k < r := Nat.mod_lt _ (by omega)
      if hfwd : (i.val < j.val ∧ q < r) ∨ (j.val < i.val ∧ r ≤ q) then
        (⟨2 * k, by omega⟩, ⟨2 * s, by omega⟩)
      else
        (⟨2 * k + 1, by omega⟩, ⟨2 * s - 1, by omega⟩)

private lemma waleckiVertex_zero_val (r : ℕ) (k : Fin r) (t : Fin (2 * r + 1)) (ht : t.val = 0) :
    (waleckiVertex r k t).val = 2 * r := by
  simp [waleckiVertex, ht]

private lemma waleckiVertex_odd_val (r : ℕ) (k : Fin r) (t : Fin (2 * r + 1)) (ht : t.val % 2 = 1) :
    (waleckiVertex r k t).val = (k.val + t.val / 2) % (2 * r) := by
  have ht0 : t.val ≠ 0 := by omega
  simp [waleckiVertex, ht0, ht]

private lemma waleckiVertex_even_val (r : ℕ) (k : Fin r) (t : Fin (2 * r + 1))
    (ht0 : t.val ≠ 0) (ht : t.val % 2 = 0) :
    (waleckiVertex r k t).val = (k.val + 2 * r - 1 - (t.val / 2 - 1)) % (2 * r) := by
  have ht1 : ¬ t.val % 2 = 1 := by omega
  simp [waleckiVertex, ht0, ht1]

private lemma div_eq_zero_or_one_of_lt_two_mul {x r : ℕ} (hx : x < 2 * r) :
    x / r = 0 ∨ x / r = 1 := by
  have hlt2 : x / r < 2 := Nat.div_lt_of_lt_mul (by omega)
  rcases Nat.lt_or_ge (x / r) 1 with h0 | h1
  · exact Or.inl (Nat.lt_one_iff.mp h0)
  · exact Or.inr (Nat.le_antisymm (Nat.le_of_lt_succ hlt2) h1)

private lemma waleckiDirPerm_arcInv (r : ℕ) (hr : 1 ≤ r) (i j : Fin (2 * r + 1)) (hij : i ≠ j) :
    waleckiDirPerm r (waleckiArcInv r hr i j hij).1 (waleckiArcInv r hr i j hij).2 = i ∧
    waleckiDirPerm r (waleckiArcInv r hr i j hij).1 (cycNext (waleckiArcInv r hr i j hij).2) = j
      := by
  have hi_ne_j : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
  have hi_le : i.val ≤ 2 * r := Nat.lt_succ_iff.mp i.isLt
  have hj_le : j.val ≤ 2 * r := Nat.lt_succ_iff.mp j.isLt
  rw [Fin.ext_iff, Fin.ext_iff]
  dsimp only [waleckiArcInv]
  by_cases hi : i.val = 2 * r
  · rw [dite_eq_left_of_eq_true (eq_true hi)]
    by_cases hj : j.val < r
    · rw [dite_eq_left_of_eq_true (eq_true hj)]
      rw [waleckiDirPerm_even_val _ _ (by dsimp; omega),
        waleckiDirPerm_even_val _ _ (by dsimp; omega),
        waleckiVertex_zero_val _ _ _ rfl,
        waleckiVertex_odd_val _ _ _ (by
          simp only [cycNext_val, Nat.mod_eq_of_lt (show 0 + 1 < 2 * r + 1 by omega)])]
      refine ⟨hi.symm, ?_⟩
      simp only [cycNext_val, Nat.mod_eq_of_lt (show 0 + 1 < 2 * r + 1 by omega),
        show (0 + 1) / 2 = 0 by omega, Nat.add_zero]
      rw [show (2 * j.val) / 2 = j.val by omega,
        Nat.mod_eq_of_lt (show j.val < 2 * r by omega)]
    · rw [dite_eq_right_of_eq_false (eq_false hj)]
      rw [waleckiDirPerm_odd_val _ _ (by dsimp; omega),
        waleckiDirPerm_odd_val _ _ (by dsimp; omega),
        waleckiVertex_zero_val _ _ _ (by dsimp; omega),
        waleckiVertex_even_val _ _ _ (by
          simp only [cycNext_val]; rw [Nat.mod_self]; omega) (by
          simp only [cycNext_val]; rw [Nat.mod_self]; omega)]
      refine ⟨hi.symm, ?_⟩
      simp only [cycNext_val, Nat.mod_self]
      rw [show (2 * (j.val - r) + 1) / 2 + 2 * r - 1 - ((2 * r - 0) / 2 - 1) = j.val by omega,
        Nat.mod_eq_of_lt (show j.val < 2 * r by omega)]
  · rw [dite_eq_right_of_eq_false (eq_false hi)]
    by_cases hj : j.val = 2 * r
    · rw [dite_eq_left_of_eq_true (eq_true hj)]
      by_cases hi_lt : i.val < r
      · rw [dite_eq_left_of_eq_true (eq_true hi_lt)]
        rw [waleckiDirPerm_odd_val _ _ (by dsimp; omega),
          waleckiDirPerm_odd_val _ _ (by dsimp; omega),
          waleckiVertex_odd_val _ _ _ (by dsimp; omega),
          waleckiVertex_zero_val _ _ _ (by
            simp only [cycNext_val,
              Nat.mod_eq_of_lt (show 2 * r - 1 + 1 < 2 * r + 1 by omega)]
            omega)]
        refine ⟨?_, hj.symm⟩
        rw [show (2 * i.val + 1) / 2 + (2 * r - (2 * r - 1)) / 2 = i.val by omega,
          Nat.mod_eq_of_lt (show i.val < 2 * r by omega)]
      · rw [dite_eq_right_of_eq_false (eq_false hi_lt)]
        rw [waleckiDirPerm_even_val _ _ (by dsimp; omega),
          waleckiDirPerm_even_val _ _ (by dsimp; omega),
          waleckiVertex_even_val _ _ _ (by dsimp; omega) (by dsimp; omega),
          waleckiVertex_zero_val _ _ _ (by simp only [cycNext_val]; exact Nat.mod_self _)]
        refine ⟨?_, hj.symm⟩
        rw [show (2 * (i.val - r)) / 2 + 2 * r - 1 - ((2 * r) / 2 - 1) = i.val by omega,
          Nat.mod_eq_of_lt (show i.val < 2 * r by omega)]
    · rw [dite_eq_right_of_eq_false (eq_false hj)]
      set d := (j.val + 2 * r - i.val) % (2 * r)
      have hd_lt : d < 2 * r := Nat.mod_lt _ (by omega)
      have hd_pos : 0 < d := by
        dsimp [d]
        by_cases hlt : i.val < j.val
        · rw [show j.val + 2 * r - i.val = 2 * r + (j.val - i.val) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (show j.val - i.val < 2 * r by omega)]; omega
        · rw [Nat.mod_eq_of_lt (show j.val + 2 * r - i.val < 2 * r by omega)]; omega
      by_cases hd_odd : d % 2 = 1
      · rw [dite_eq_left_of_eq_true (eq_true hd_odd)]
        by_cases hd1 : d = 1
        · rw [dite_eq_left_of_eq_true (eq_true hd1)]
          have hj_step : j.val = (i.val + 1) % (2 * r) := by
            by_cases htop : i.val + 1 < 2 * r
            · rw [Nat.mod_eq_of_lt htop]
              by_cases hlt : i.val < j.val
              · dsimp [d] at hd1
                rw [show j.val + 2 * r - i.val = 2 * r + (j.val - i.val) by omega,
                  Nat.add_mod_left, Nat.mod_eq_of_lt (show j.val - i.val < 2 * r by omega)] at hd1
                omega
              · dsimp [d] at hd1
                rw [Nat.mod_eq_of_lt (show j.val + 2 * r - i.val < 2 * r by omega)] at hd1
                omega
            · have hi_top : i.val = 2 * r - 1 := by omega
              rw [show i.val + 1 = 2 * r by omega, Nat.mod_self]
              dsimp [d] at hd1
              rw [hi_top, show j.val + 2 * r - (2 * r - 1) = j.val + 1 by omega,
                Nat.mod_eq_of_lt (show j.val + 1 < 2 * r by omega)] at hd1
              omega
          by_cases hi_rev : i.val < r - 1 ∨ i.val = 2 * r - 1
          · rw [dite_eq_left_of_eq_true (eq_true hi_rev)]
            rw [waleckiDirPerm_odd_val _ _ (by dsimp; omega),
              waleckiDirPerm_odd_val _ _ (by dsimp; omega),
              waleckiVertex_even_val _ _ _ (by dsimp; omega) (by dsimp; omega),
              waleckiVertex_odd_val _ _ _ (by
                simp only [cycNext_val]
                rw [show 2 * r - 2 + 1 = 2 * r - 1 by omega,
                  Nat.mod_eq_of_lt (show 2 * r - 1 < 2 * r + 1 by omega)]
                omega)]
            simp only [cycNext_val,
              show 2 * r - 2 + 1 = 2 * r - 1 by omega,
              Nat.mod_eq_of_lt (show 2 * r - 1 < 2 * r + 1 by omega),
              show (2 * ((i.val + 1) % r) + 1) / 2 = (i.val + 1) % r by omega,
              show (1 : ℕ) / 2 = 0 by omega,
              show 2 * r - (2 * r - 2) = 2 by omega,
              show 2 * r - (2 * r - 1) = 1 by omega,
              show (2 : ℕ) / 2 - 1 = 0 by omega, Nat.sub_zero, Nat.add_zero]
            rcases hi_rev with hi_small | hi_top
            · have hk_val : (i.val + 1) % r = i.val + 1 := Nat.mod_eq_of_lt (by omega)
              rw [hk_val]
              refine ⟨?_, ?_⟩
              · rw [show i.val + 1 + 2 * r - 1 = 2 * r + i.val by omega,
                  Nat.add_mod_left, Nat.mod_eq_of_lt (show i.val < 2 * r by omega)]
              · rw [Nat.mod_eq_of_lt (show i.val + 1 < 2 * r by omega), hj_step,
                  Nat.mod_eq_of_lt (show i.val + 1 < 2 * r by omega)]
            · have hk_val : (i.val + 1) % r = 0 := by
                rw [hi_top, show 2 * r - 1 + 1 = r * 2 by omega]
                exact Nat.mul_mod_right r 2
              rw [hk_val]
              refine ⟨?_, ?_⟩
              · rw [show 0 + 2 * r - 1 = 2 * r - 1 by omega,
                  Nat.mod_eq_of_lt (show 2 * r - 1 < 2 * r by omega), hi_top]
              · rw [Nat.mod_eq_of_lt (show 0 < 2 * r by omega), hj_step, hi_top,
                  show 2 * r - 1 + 1 = 2 * r by omega, Nat.mod_self]
          · rw [dite_eq_right_of_eq_false (eq_false hi_rev)]
            have hi_mid1 : r - 1 ≤ i.val := by omega
            have hi_mid2 : i.val < 2 * r - 1 := by omega
            rw [waleckiDirPerm_even_val _ _ (by dsimp; omega),
              waleckiDirPerm_even_val _ _ (by dsimp; omega),
              waleckiVertex_odd_val _ _ _ (by dsimp; omega),
              waleckiVertex_even_val _ _ _ (by
                simp only [cycNext_val,
                  Nat.mod_eq_of_lt (show 2 * r - 1 + 1 < 2 * r + 1 by omega)]
                omega) (by
                simp only [cycNext_val,
                  Nat.mod_eq_of_lt (show 2 * r - 1 + 1 < 2 * r + 1 by omega)]
                omega)]
            simp only [cycNext_val,
              show (2 * r - 1 + 1) % (2 * r + 1) = 2 * r by
                rw [show 2 * r - 1 + 1 = 2 * r by omega]; exact Nat.mod_eq_of_lt (by omega),
              show (2 * (i.val + 1 - r)) / 2 = i.val + 1 - r by omega,
              show (2 * r - 1) / 2 = r - 1 by omega,
              show (2 * r) / 2 - 1 = r - 1 by omega]
            refine ⟨?_, ?_⟩
            · rw [show i.val + 1 - r + (r - 1) = i.val by omega,
                Nat.mod_eq_of_lt (show i.val < 2 * r by omega)]
            · rw [show i.val + 1 - r + 2 * r - 1 - (r - 1) = i.val + 1 by omega,
                Nat.mod_eq_of_lt (show i.val + 1 < 2 * r by omega), hj_step,
                Nat.mod_eq_of_lt (show i.val + 1 < 2 * r by omega)]
        · rw [dite_eq_right_of_eq_false (eq_false hd1)]
          by_cases hd2r : d = 2 * r - 1
          · rw [dite_eq_left_of_eq_true (eq_true hd2r)]
            have hj_back : j.val + 1 = i.val ∨ (j.val = 2 * r - 1 ∧ i.val = 0) := by
              by_cases hlt : i.val < j.val
              · dsimp [d] at hd2r
                rw [show j.val + 2 * r - i.val = 2 * r + (j.val - i.val) by omega,
                  Nat.add_mod_left, Nat.mod_eq_of_lt (show j.val - i.val < 2 * r by omega)] at hd2r
                exact Or.inr ⟨by omega, by omega⟩
              · dsimp [d] at hd2r
                rw [Nat.mod_eq_of_lt (show j.val + 2 * r - i.val < 2 * r by omega)] at hd2r
                exact Or.inl (by omega)
            by_cases hi_lt : i.val < r
            · rw [dite_eq_left_of_eq_true (eq_true hi_lt)]
              rw [waleckiDirPerm_even_val _ _ (by dsimp; omega),
                waleckiDirPerm_even_val _ _ (by dsimp; omega),
                waleckiVertex_odd_val _ _ _ (by dsimp only),
                waleckiVertex_even_val _ _ _ (by
                  simp only [cycNext_val, Nat.mod_eq_of_lt (show 1 + 1 < 2 * r + 1 by omega)]
                  omega) (by
                  simp only [cycNext_val, Nat.mod_eq_of_lt (show 1 + 1 < 2 * r + 1 by omega)])]
              simp only [cycNext_val,
                show (1 + 1) % (2 * r + 1) = 2 by exact Nat.mod_eq_of_lt (by omega),
                show (2 * i.val) / 2 = i.val by omega,
                show (1 : ℕ) / 2 = 0 by omega, Nat.add_zero,
                Nat.mod_eq_of_lt (show i.val < 2 * r by omega),
                show (2 : ℕ) / 2 - 1 = 0 by omega]
              refine ⟨trivial, ?_⟩
              by_cases hi0 : i.val = 0
              · rw [hi0, show 0 + 2 * r - 1 - 0 = 2 * r - 1 by omega,
                  Nat.mod_eq_of_lt (show 2 * r - 1 < 2 * r by omega)]
                omega
              · rw [show i.val + 2 * r - 1 - 0 = 2 * r + (i.val - 1) by omega,
                  Nat.add_mod_left, Nat.mod_eq_of_lt (show i.val - 1 < 2 * r by omega)]
                omega
            · rw [dite_eq_right_of_eq_false (eq_false hi_lt)]
              rw [waleckiDirPerm_odd_val _ _ (by dsimp; omega),
                waleckiDirPerm_odd_val _ _ (by dsimp; omega),
                waleckiVertex_even_val _ _ _ (by dsimp; omega) (by dsimp; omega),
                waleckiVertex_odd_val _ _ _ (by
                  simp only [cycNext_val, Nat.mod_eq_of_lt (show 0 + 1 < 2 * r + 1 by omega)]
                  omega)]
              simp only [cycNext_val,
                show (0 + 1) % (2 * r + 1) = 1 by exact Nat.mod_eq_of_lt (by omega),
                show (2 * (i.val - r) + 1) / 2 = i.val - r by omega,
                Nat.sub_zero,
                show (2 * r) / 2 - 1 = r - 1 by omega,
                show (2 * r - 1) / 2 = r - 1 by omega]
              refine ⟨?_, ?_⟩
              · rw [show i.val - r + 2 * r - 1 - (r - 1) = i.val by omega,
                  Nat.mod_eq_of_lt (show i.val < 2 * r by omega)]
              · rw [show i.val - r + (r - 1) = i.val - 1 by omega,
                  Nat.mod_eq_of_lt (show i.val - 1 < 2 * r by omega)]
                omega
          · rw [dite_eq_right_of_eq_false (eq_false hd2r)]
            have hd_div_pos : 1 ≤ (j.val + 2 * r - i.val) % (2 * r) / 2 := by
              change 1 ≤ d / 2; omega
            have hd_div_lt : (j.val + 2 * r - i.val) % (2 * r) / 2 < r - 1 := by
              change d / 2 < r - 1; omega
            set q := (j.val + i.val + 1) / 2
            have hq_eq := Nat.div_add_mod q r
            have hm_lt := Nat.mod_lt q (show 0 < r by omega)
            have hq_cases := div_eq_zero_or_one_of_lt_two_mul (show q < 2 * r by omega)
            have hd_rel : (i.val < j.val ∧ d = j.val - i.val) ∨
                (j.val < i.val ∧ d = j.val + 2 * r - i.val) := by
              by_cases hlt : i.val < j.val
              · left; refine ⟨hlt, ?_⟩
                dsimp [d]
                rw [show j.val + 2 * r - i.val = 2 * r + (j.val - i.val) by omega,
                  Nat.add_mod_left, Nat.mod_eq_of_lt (show j.val - i.val < 2 * r by omega)]
              · right; refine ⟨by omega, ?_⟩
                dsimp [d]; rw [Nat.mod_eq_of_lt (show j.val + 2 * r - i.val < 2 * r by omega)]
            by_cases hfwd_odd : (i.val < j.val ∧ r ≤ q) ∨ (j.val < i.val ∧ q < r)
            · rw [dite_eq_left_of_eq_true (eq_true hfwd_odd)]
              rw [waleckiDirPerm_even_val _ _ (by dsimp; omega),
                waleckiDirPerm_even_val _ _ (by dsimp; omega),
                waleckiVertex_odd_val _ _ _ (by dsimp; omega),
                waleckiVertex_even_val _ _ _ (by
                  simp only [cycNext_val]
                  have ht_lt : 2 * (r - 1 - (j.val + 2 * r - i.val) % (2 * r) / 2) + 1 + 1 <
                      2 * r + 1 := by omega
                  rw [Nat.mod_eq_of_lt ht_lt]
                  omega) (by
                  simp only [cycNext_val]
                  have ht_lt : 2 * (r - 1 - (j.val + 2 * r - i.val) % (2 * r) / 2) + 1 + 1 <
                      2 * r + 1 := by omega
                  rw [Nat.mod_eq_of_lt ht_lt]
                  omega)]
              simp only [cycNext_val,
                Nat.mod_eq_of_lt (show 2 * (r - 1 - (j.val + 2 * r - i.val) % (2 * r) / 2) + 1 + 1 <
                  2 * r + 1 by omega),
                show 2 * ((j.val + i.val + 1) / 2 % r) / 2 = q % r by dsimp [q]; omega,
                show (2 * (r - 1 - (j.val + 2 * r - i.val) % (2 * r) / 2) + 1) / 2 =
                  r - 1 - (j.val + 2 * r - i.val) % (2 * r) / 2 by omega,
                show (2 * (r - 1 - (j.val + 2 * r - i.val) % (2 * r) / 2) + 1 + 1) / 2 - 1 =
                  r - 1 - (j.val + 2 * r - i.val) % (2 * r) / 2 by omega]
              rcases hq_cases with hq0 | hq1 <;> rcases hd_rel with ⟨hlt, hdeq⟩ | ⟨hlt, hdeq⟩
              · rw [hq0, mul_zero, zero_add] at hq_eq
                have hqr : q < r := hq_eq ▸ hm_lt
                omega
              · rw [hq0, mul_zero, zero_add] at hq_eq
                have hk_val : q % r = q := by omega
                have hs_val : (j.val + 2 * r - i.val) % (2 * r) / 2 =
                    (j.val + 2 * r - i.val) / 2 := by
                  change d / 2 = _; omega
                rw [hk_val, hs_val]
                set s := (j.val + 2 * r - i.val) / 2
                have hs_pos : 1 ≤ s := by dsimp [s]; omega
                have hs_lt : s < r - 1 := by dsimp [s]; omega
                have hd_odd2 : (j.val + 2 * r - i.val) % 2 = 1 := by omega
                have h2q : 2 * q = j.val + i.val + 1 := by dsimp [q]; omega
                have h2s : 2 * s = j.val + 2 * r - i.val - 1 := by dsimp [s]; omega
                refine ⟨?_, ?_⟩
                · rw [show q + (r - 1 - s) = i.val by omega,
                    Nat.mod_eq_of_lt (show i.val < 2 * r by omega)]
                · rw [show q + 2 * r - 1 - (r - 1 - s) = 2 * r + j.val by omega,
                    Nat.add_mod_left, Nat.mod_eq_of_lt (show j.val < 2 * r by omega)]
              · rw [hq1, mul_one] at hq_eq
                have hk_val : q % r = q - r := by omega
                have hs_val : (j.val + 2 * r - i.val) % (2 * r) / 2 = (j.val - i.val) / 2 := by
                  change d / 2 = _; omega
                rw [hk_val, hs_val]
                set s := (j.val - i.val) / 2
                have hs_pos : 1 ≤ s := by dsimp [s]; omega
                have hs_lt : s < r - 1 := by dsimp [s]; omega
                have hd_odd1 : (j.val - i.val) % 2 = 1 := by omega
                have h2q : 2 * q = j.val + i.val + 1 := by dsimp [q]; omega
                have h2s : 2 * s = j.val - i.val - 1 := by dsimp [s]; omega
                refine ⟨?_, ?_⟩
                · rw [show q - r + (r - 1 - s) = i.val by omega,
                    Nat.mod_eq_of_lt (show i.val < 2 * r by omega)]
                · rw [show q - r + 2 * r - 1 - (r - 1 - s) = j.val by omega,
                    Nat.mod_eq_of_lt (show j.val < 2 * r by omega)]
              · rw [hq1, mul_one] at hq_eq
                have hqr : r ≤ q := by omega
                omega
            · rw [dite_eq_right_of_eq_false (eq_false hfwd_odd)]
              rw [waleckiDirPerm_odd_val _ _ (by dsimp; omega),
                waleckiDirPerm_odd_val _ _ (by dsimp; omega),
                waleckiVertex_even_val _ _ _ (by dsimp; omega) (by dsimp; omega),
                waleckiVertex_odd_val _ _ _ (by
                  simp only [cycNext_val]
                  have ht_lt : 2 * (r - 1 - (j.val + 2 * r - i.val) % (2 * r) / 2) + 1 <
                      2 * r + 1 := by omega
                  rw [Nat.mod_eq_of_lt ht_lt]
                  omega)]
              simp only [cycNext_val,
                Nat.mod_eq_of_lt (show 2 * (r - 1 - (j.val + 2 * r - i.val) % (2 * r) / 2) + 1 <
                  2 * r + 1 by omega),
                show (2 * ((j.val + i.val + 1) / 2 % r) + 1) / 2 = q % r by dsimp [q]; omega,
                show (2 * r - 2 * (r - 1 - (j.val + 2 * r - i.val) % (2 * r) / 2)) / 2 - 1 =
                  (j.val + 2 * r - i.val) % (2 * r) / 2 by omega,
                show (2 * r - (2 * (r - 1 - (j.val + 2 * r - i.val) % (2 * r) / 2) + 1)) / 2 =
                  (j.val + 2 * r - i.val) % (2 * r) / 2 by omega]
              rcases hq_cases with hq0 | hq1 <;> rcases hd_rel with ⟨hlt, hdeq⟩ | ⟨hlt, hdeq⟩
              · rw [hq0, mul_zero, zero_add] at hq_eq
                have hk_val : q % r = q := by omega
                have hs_val : (j.val + 2 * r - i.val) % (2 * r) / 2 = (j.val - i.val) / 2 := by
                  change d / 2 = _; omega
                rw [hk_val, hs_val]
                set s := (j.val - i.val) / 2
                have hs_pos : 1 ≤ s := by dsimp [s]; omega
                have hs_lt : s < r - 1 := by dsimp [s]; omega
                have hd_odd1 : (j.val - i.val) % 2 = 1 := by omega
                have h2q : 2 * q = j.val + i.val + 1 := by dsimp [q]; omega
                have h2s : 2 * s = j.val - i.val - 1 := by dsimp [s]; omega
                refine ⟨?_, ?_⟩
                · rw [show q + 2 * r - 1 - s = 2 * r + i.val by omega,
                    Nat.add_mod_left, Nat.mod_eq_of_lt (show i.val < 2 * r by omega)]
                · rw [show q + s = j.val by omega,
                    Nat.mod_eq_of_lt (show j.val < 2 * r by omega)]
              · rw [hq0, mul_zero, zero_add] at hq_eq
                have hqr : q < r := hq_eq ▸ hm_lt
                omega
              · rw [hq1, mul_one] at hq_eq
                have hqr : r ≤ q := by omega
                omega
              · rw [hq1, mul_one] at hq_eq
                have hk_val : q % r = q - r := by omega
                have hs_val : (j.val + 2 * r - i.val) % (2 * r) / 2 =
                    (j.val + 2 * r - i.val) / 2 := by
                  change d / 2 = _; omega
                rw [hk_val, hs_val]
                set s := (j.val + 2 * r - i.val) / 2
                have hs_pos : 1 ≤ s := by dsimp [s]; omega
                have hs_lt : s < r - 1 := by dsimp [s]; omega
                have hd_odd2 : (j.val + 2 * r - i.val) % 2 = 1 := by omega
                have h2q : 2 * q = j.val + i.val + 1 := by dsimp [q]; omega
                have h2s : 2 * s = j.val + 2 * r - i.val - 1 := by dsimp [s]; omega
                refine ⟨?_, ?_⟩
                · rw [show q - r + 2 * r - 1 - s = i.val by omega,
                    Nat.mod_eq_of_lt (show i.val < 2 * r by omega)]
                · rw [show q - r + s = j.val by omega,
                    Nat.mod_eq_of_lt (show j.val < 2 * r by omega)]
      · rw [dite_eq_right_of_eq_false (eq_false hd_odd)]
        have hd_div_pos : 1 ≤ (j.val + 2 * r - i.val) % (2 * r) / 2 := by
          change 1 ≤ d / 2; omega
        have hd_div_lt : (j.val + 2 * r - i.val) % (2 * r) / 2 < r := by
          change d / 2 < r; omega
        set q := (i.val + j.val) / 2
        have hq_eq := Nat.div_add_mod q r
        have hm_lt := Nat.mod_lt q (show 0 < r by omega)
        have hq_cases := div_eq_zero_or_one_of_lt_two_mul (show q < 2 * r by omega)
        have hd_rel : (i.val < j.val ∧ d = j.val - i.val) ∨
            (j.val < i.val ∧ d = j.val + 2 * r - i.val) := by
          by_cases hlt : i.val < j.val
          · left; refine ⟨hlt, ?_⟩
            dsimp [d]
            rw [show j.val + 2 * r - i.val = 2 * r + (j.val - i.val) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (show j.val - i.val < 2 * r by omega)]
          · right; refine ⟨by omega, ?_⟩
            dsimp [d]; rw [Nat.mod_eq_of_lt (show j.val + 2 * r - i.val < 2 * r by omega)]
        by_cases hfwd : (i.val < j.val ∧ q < r) ∨ (j.val < i.val ∧ r ≤ q)
        · rw [dite_eq_left_of_eq_true (eq_true hfwd)]
          rw [waleckiDirPerm_even_val _ _ (by dsimp; omega),
            waleckiDirPerm_even_val _ _ (by dsimp; omega),
            waleckiVertex_even_val _ _ _ (by dsimp; omega) (by dsimp; omega),
            waleckiVertex_odd_val _ _ _ (by
              simp only [cycNext_val]
              rw [Nat.mod_eq_of_lt (show 2 * ((j.val + 2 * r - i.val) % (2 * r) / 2) + 1 < 2 * r +
                1 by omega)]
              omega)]
          simp only [cycNext_val,
            Nat.mod_eq_of_lt (show 2 * ((j.val + 2 * r - i.val) % (2 * r) / 2) + 1 < 2 * r + 1 by
              omega),
            show 2 * ((i.val + j.val) / 2 % r) / 2 = q % r by dsimp [q]; omega,
            show 2 * ((j.val + 2 * r - i.val) % (2 * r) / 2) / 2 =
              (j.val + 2 * r - i.val) % (2 * r) / 2 by omega,
            show (2 * ((j.val + 2 * r - i.val) % (2 * r) / 2) + 1) / 2 =
              (j.val + 2 * r - i.val) % (2 * r) / 2 by omega]
          have hq_even : (i.val + j.val) % 2 = 0 := by
            rcases hd_rel with ⟨_, hdeq⟩ | ⟨_, hdeq⟩ <;> omega
          have h2q_all : 2 * q = i.val + j.val := by
            have := Nat.div_add_mod (i.val + j.val) 2; dsimp [q]; omega
          have h2d_all : 2 * (d / 2) = d := by
            have := Nat.div_add_mod d 2; omega
          rcases hq_cases with hq0 | hq1 <;> rcases hd_rel with ⟨hlt, hdeq⟩ | ⟨hlt, hdeq⟩
          · rw [hq0, mul_zero, zero_add] at hq_eq
            have hk_val : q % r = q := by omega
            have hs_val : (j.val + 2 * r - i.val) % (2 * r) / 2 = (j.val - i.val) / 2 := by
              change d / 2 = _; omega
            rw [hk_val, hs_val]
            set s := (j.val - i.val) / 2
            have hs_pos : 1 ≤ s := by dsimp [s]; omega
            have hs_lt : s < r := by dsimp [s]; omega
            have hd_ev1 : (j.val - i.val) % 2 = 0 := by omega
            have hq_ev1 : (i.val + j.val) % 2 = 0 := by omega
            have h2q : 2 * q = i.val + j.val := by dsimp [q]; omega
            have h2s : 2 * s = j.val - i.val := by dsimp [s]; omega
            have hqs1 : 2 * q + 2 * s = 2 * j.val := by omega
            have hqs2 : 2 * q - 2 * s = 2 * i.val := by omega
            refine ⟨?_, ?_⟩
            · rw [show q + 2 * r - 1 - (s - 1) = 2 * r + i.val by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt (show i.val < 2 * r by omega)]
            · rw [show q + s = j.val by omega,
                Nat.mod_eq_of_lt (show j.val < 2 * r by omega)]
          · rw [hq0, mul_zero, zero_add] at hq_eq
            have hqr : q < r := hq_eq ▸ hm_lt
            omega
          · rw [hq1, mul_one] at hq_eq
            have hqr : r ≤ q := by omega
            omega
          · rw [hq1, mul_one] at hq_eq
            have hk_val : q % r = q - r := by omega
            have hs_val : (j.val + 2 * r - i.val) % (2 * r) / 2 = (j.val + 2 * r - i.val) / 2 := by
              change d / 2 = _; omega
            rw [hk_val, hs_val]
            set s := (j.val + 2 * r - i.val) / 2
            have hs_pos : 1 ≤ s := by dsimp [s]; omega
            have hs_lt : s < r := by dsimp [s]; omega
            have hd_ev2 : (j.val + 2 * r - i.val) % 2 = 0 := by omega
            have hq_ev2 : (i.val + j.val) % 2 = 0 := by omega
            have h2q : 2 * q = i.val + j.val := by dsimp [q]; omega
            have h2s : 2 * s = j.val + 2 * r - i.val := by dsimp [s]; omega
            have hqs1 : 2 * q + 2 * s = 2 * (j.val + r) := by omega
            have hqs2 : 2 * q + 2 * r - 2 * s = 2 * i.val := by omega
            refine ⟨?_, ?_⟩
            · rw [show q - r + 2 * r - 1 - (s - 1) = i.val by omega,
                Nat.mod_eq_of_lt (show i.val < 2 * r by omega)]
            · rw [show q - r + s = j.val by omega,
                Nat.mod_eq_of_lt (show j.val < 2 * r by omega)]
        · rw [dite_eq_right_of_eq_false (eq_false hfwd)]
          rw [waleckiDirPerm_odd_val _ _ (by dsimp; omega),
            waleckiDirPerm_odd_val _ _ (by dsimp; omega),
            waleckiVertex_odd_val _ _ _ (by dsimp; omega),
            waleckiVertex_even_val _ _ _ (by
              simp only [cycNext_val]
              have hd2_lt : 2 * (d / 2) - 1 + 1 < 2 * r + 1 := by omega
              rw [Nat.mod_eq_of_lt hd2_lt]
              omega) (by
              simp only [cycNext_val]
              have hd2_lt : 2 * (d / 2) - 1 + 1 < 2 * r + 1 := by omega
              rw [Nat.mod_eq_of_lt hd2_lt]
              omega)]
          simp only [cycNext_val,
            Nat.mod_eq_of_lt (show 2 * ((j.val + 2 * r - i.val) % (2 * r) / 2) - 1 + 1 < 2 * r + 1
              by omega),
            show (2 * ((i.val + j.val) / 2 % r) + 1) / 2 = q % r by dsimp [q]; omega,
            show (2 * r - (2 * ((j.val + 2 * r - i.val) % (2 * r) / 2) - 1)) / 2 =
              r - (j.val + 2 * r - i.val) % (2 * r) / 2 by omega,
            show (2 * r - (2 * ((j.val + 2 * r - i.val) % (2 * r) / 2) - 1 + 1)) / 2 - 1 =
              r - (j.val + 2 * r - i.val) % (2 * r) / 2 - 1 by omega]
          have hq_even : (i.val + j.val) % 2 = 0 := by
            rcases hd_rel with ⟨_, hdeq⟩ | ⟨_, hdeq⟩ <;> omega
          have h2q_all : 2 * q = i.val + j.val := by
            have := Nat.div_add_mod (i.val + j.val) 2; dsimp [q]; omega
          have h2d_all : 2 * (d / 2) = d := by
            have := Nat.div_add_mod d 2; omega
          rcases hq_cases with hq0 | hq1 <;> rcases hd_rel with ⟨hlt, hdeq⟩ | ⟨hlt, hdeq⟩
          · rw [hq0, mul_zero, zero_add] at hq_eq
            have hqr : q < r := hq_eq ▸ hm_lt
            omega
          · rw [hq0, mul_zero, zero_add] at hq_eq
            have hk_val : q % r = q := by omega
            have hs_val : (j.val + 2 * r - i.val) % (2 * r) / 2 = (j.val + 2 * r - i.val) / 2 := by
              change d / 2 = _; omega
            rw [hk_val, hs_val]
            set s := (j.val + 2 * r - i.val) / 2
            have hs_pos : 1 ≤ s := by dsimp [s]; omega
            have hs_lt : s < r := by dsimp [s]; omega
            have hd_ev2 : (j.val + 2 * r - i.val) % 2 = 0 := by omega
            have hq_ev2 : (i.val + j.val) % 2 = 0 := by omega
            have h2q : 2 * q = i.val + j.val := by dsimp [q]; omega
            have h2s : 2 * s = j.val + 2 * r - i.val := by dsimp [s]; omega
            have hqs1 : 2 * q + 2 * s = 2 * (j.val + r) := by omega
            have hqs2 : 2 * q + 2 * r - 2 * s = 2 * i.val := by omega
            refine ⟨?_, ?_⟩
            · rw [show q + (r - s) = i.val by omega,
                Nat.mod_eq_of_lt (show i.val < 2 * r by omega)]
            · rw [show q + 2 * r - 1 - (r - s - 1) = 2 * r + j.val by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt (show j.val < 2 * r by omega)]
          · rw [hq1, mul_one] at hq_eq
            have hk_val : q % r = q - r := by omega
            have hs_val : (j.val + 2 * r - i.val) % (2 * r) / 2 = (j.val - i.val) / 2 := by
              change d / 2 = _; omega
            rw [hk_val, hs_val]
            set s := (j.val - i.val) / 2
            have hs_pos : 1 ≤ s := by dsimp [s]; omega
            have hs_lt : s < r := by dsimp [s]; omega
            have hd_ev1 : (j.val - i.val) % 2 = 0 := by omega
            have hq_ev1 : (i.val + j.val) % 2 = 0 := by omega
            have h2q : 2 * q = i.val + j.val := by dsimp [q]; omega
            have h2s : 2 * s = j.val - i.val := by dsimp [s]; omega
            have hqs1 : 2 * q + 2 * s = 2 * j.val := by omega
            have hqs2 : 2 * q - 2 * s = 2 * i.val := by omega
            refine ⟨?_, ?_⟩
            · rw [show q - r + (r - s) = i.val by omega,
                Nat.mod_eq_of_lt (show i.val < 2 * r by omega)]
            · rw [show q - r + 2 * r - 1 - (r - s - 1) = j.val by omega,
                Nat.mod_eq_of_lt (show j.val < 2 * r by omega)]
          · rw [hq1, mul_one] at hq_eq
            have hqr : r ≤ q := by omega
            omega

/-- Walecki's construction: for every odd $n = 2r + 1 \ge 3$, there exist $n - 1$ cyclic orders of
`Fin n` covering every ordered pair of distinct elements once. -/
theorem exists_directedCycleCover_odd (r : ℕ) (hr : 1 ≤ r) :
    ∃ π : Fin (2 * r) → Equiv.Perm (Fin (2 * r + 1)),
      IsDirectedCycleCover (2 * r + 1) (2 * r) 1 π := by
  refine ⟨waleckiDirPerm r, isDirectedCycleCover_one_of_rightInv (by omega)
    (by rw [show 2 * r + 1 - 1 = 2 * r by omega]; ring)
    (waleckiDirPerm r) (waleckiArcInv r hr) (waleckiDirPerm_arcInv r hr)⟩

/-! ### Explicit `n = 8` cover and Lemma 6.2 -/

private def eightCycleRaw : Fin 7 → Fin 8 → Fin 8
  | 0 => ![6, 7, 0, 5, 1, 4, 2, 3]
  | 1 => ![6, 4, 3, 5, 2, 0, 7, 1]
  | 2 => ![6, 5, 4, 0, 3, 1, 7, 2]
  | 3 => ![6, 3, 2, 7, 4, 1, 5, 0]
  | 4 => ![6, 2, 1, 3, 0, 4, 7, 5]
  | 5 => ![6, 1, 0, 2, 5, 7, 3, 4]
  | 6 => ![7, 6, 0, 1, 2, 4, 5, 3]

private lemma eightCycleRaw_injective (k : Fin 7) : Function.Injective (eightCycleRaw k) := by
  fin_cases k <;> decide

private noncomputable def eightCyclePerm (k : Fin 7) : Equiv.Perm (Fin 8) :=
  Equiv.ofBijective (eightCycleRaw k)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨eightCycleRaw_injective k, rfl⟩)

/-- Explicit $7$-cycle decomposition of $K^*_8$ (the $n = 8$ base case of Tillson's theorem):
every ordered pair of distinct elements of `Fin 8` is consecutive once. -/
theorem exists_directedCycleCover_eight :
    ∃ π : Fin 7 → Equiv.Perm (Fin 8), IsDirectedCycleCover 8 7 1 π := by
  refine ⟨eightCyclePerm, ?_⟩
  have hall : ∀ i j : Fin 8, i ≠ j →
      (Finset.univ.filter fun p : Fin 7 × Fin 8 ↦
        eightCycleRaw p.1 p.2 = i ∧ eightCycleRaw p.1 (cycNext p.2) = j).card = 1 := by
    decide
  intro i j hij
  have heq := hall i j hij
  rw [← heq]
  congr 1

end Papers.arxiv_2610_33653
