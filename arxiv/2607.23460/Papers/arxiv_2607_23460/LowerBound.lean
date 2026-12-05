module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fuwei Xie, "A Linear-Time Residue Bound for
   a One-Dimensional (L,V,W) Block-Cover Problem, and a Sharp Heavy-Base Threshold for its
   Exactness", arXiv:2607.23460, https://arxiv.org/abs/2607.23460. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23460.Defs
public import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Lower Bound Proofs for Algorithm 1 (`ResidueBound`)

This module formalizes Section 4 (and the Remark 1 fold variant from Section 3 plus the Section 2
running-example cost table for `(3, 6, 4)`) of `arXiv:2607.23460`.

## Main results

* `Papers.arxiv_2607_23460.class_horizCover_sum`: every horizontal block covers exactly one
  column in each residue class modulo `L`.
* `Papers.arxiv_2607_23460.classSum_eq`: Lemma 1 (`lem:invariant`),
  `Σ_r = T + V * S_r + W * F_r`.
* `Papers.arxiv_2607_23460.classSum_sub_modEq`: Corollary 1 (`cor:modV`),
  `Σ_r - Σ_{r'} ≡ W * (F_r - F_{r'}) (mod V)`.
* `Papers.arxiv_2607_23460.foldArray_eq_classSum`,
  `Papers.arxiv_2607_23460.foldArraySub_modEq_classSum`: Lemma 2 (`lem:elim`) and Remark 1.
* `Papers.arxiv_2607_23460.residueBound_eq_classResidueBound`,
  `Papers.arxiv_2607_23460.residueBoundSub_eq_residueBound`,
  `Papers.arxiv_2607_23460.classResidueBound_le_optCost`,
  `Papers.arxiv_2607_23460.residueBound_le_optCost`: Proposition 1 (`prop:lb`) and Remark 1.
* `Papers.arxiv_2607_23460.colCost_364_even_infeasible_iff`: Section 2 running-example table for
  `(L, V, W) = (3, 6, 4)`.
-/

public section

namespace Papers.arxiv_2607_23460

/-! ### Lemma 1 (`lem:invariant`) and Corollary 1 (`cor:modV`) -/

/-- Every horizontal block covers exactly one column in each residue class modulo `L`, so summing
`horizCover L t c` over columns `c ≡ r (mod L)` gives the total horizontal count `∑ j, t j`. -/
theorem class_horizCover_sum {L n : ℕ} (hL : 1 ≤ L) {t : Fin n → ℕ}
    (ht : ∀ c : Fin n, n < c.1 + L → t c = 0) (r : Fin L) :
    ∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ c.1 % L = r.1), horizCover L t c =
      ∑ j : Fin n, t j := by
  classical
  have hrew :
      ∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ c.1 % L = r.1), horizCover L t c =
        ∑ c : Fin n, ∑ j : Fin n,
          if c.1 % L = r.1 ∧ j.1 + L ≤ n ∧ j.1 ≤ c.1 ∧ c.1 < j.1 + L then t j else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hcr : c.1 % L = r.1
    · simp only [hcr, true_and, ↓reduceIte]
      rw [horizCover_eq_sum, Finset.sum_filter]
    · simp only [hcr, false_and, ↓reduceIte, Finset.sum_const_zero]
  rw [hrew, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j.1 + L ≤ n
  · let d : ℕ := (r.1 + L - j.1 % L) % L
    have hd_lt : d < L := Nat.mod_lt _ (by omega)
    let c0 : Fin n := ⟨j.1 + d, by omega⟩
    have hc0_mod : c0.1 % L = r.1 := by
      have hjm : j.1 % L < L := Nat.mod_lt _ (by omega)
      have h1 : (j.1 + d) % L = ((j.1 % L) % L + (r.1 + L - j.1 % L) % L) % L := by
        rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod]
      rw [show c0.1 = j.1 + d from rfl, h1, ← Nat.add_mod]
      have h2 : j.1 % L + (r.1 + L - j.1 % L) = r.1 + L := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt r.2]
    have huniq : ∀ c : Fin n,
        (c.1 % L = r.1 ∧ j.1 + L ≤ n ∧ j.1 ≤ c.1 ∧ c.1 < j.1 + L) ↔ c = c0 := by
      intro c
      constructor
      · rintro ⟨hcm, _, hjc, hcj⟩
        ext
        exact eq_of_mod_eq_of_dist_lt (hcm.trans hc0_mod.symm)
          (by simp [c0]; omega) (by simp [c0]; omega)
      · rintro rfl
        exact ⟨hc0_mod, hj, Nat.le_add_right _ _, by simp [c0]; omega⟩
    have hsum :
        ∑ c : Fin n, (if c.1 % L = r.1 ∧ j.1 + L ≤ n ∧ j.1 ≤ c.1 ∧ c.1 < j.1 + L
            then t j else 0) =
          ∑ c : Fin n, (if c = c0 then t j else 0) :=
      Finset.sum_congr rfl fun c _ ↦ by simp only [huniq c]
    rw [hsum, Finset.sum_ite_eq' Finset.univ c0]
    simp
  · have htj : t j = 0 := ht j (by omega)
    simp only [hj, false_and, and_false, ↓reduceIte, Finset.sum_const_zero, htj]

/-- **Lemma 1 (`lem:invariant`, mod-`L` class invariant)**: in any feasible `(L, V, W)` block cover,
`Σ_r = T + V * S_r + W * F_r` for every residue class `r ∈ {0, ..., L - 1}`. -/
theorem classSum_eq {L V W n : ℕ} (hL : 1 ≤ L) {a : Fin n → ℕ} (cov : BlockCover L V W a)
    (r : Fin L) :
    classSum L a r = cov.totalHoriz + V * classSum L cov.s r + W * classSum L cov.f r := by
  rw [classSum_eq_sum, classSum_eq_sum, classSum_eq_sum, BlockCover.totalHoriz_eq_sum]
  have hsum :
      ∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ c.1 % L = r.1), a c =
        ∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ c.1 % L = r.1),
          (horizCover L cov.t c + V * cov.s c + W * cov.f c) :=
    Finset.sum_congr rfl fun c _ ↦ cov.cover c
  rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, class_horizCover_sum hL cov.t_support r]

/-- **Corollary 1 (`cor:modV`, `ZMod` form)**:
`Σ_r - Σ_{r'} = W * (F_r - F_{r'})` in `ZMod V`. -/
theorem classSum_sub_zmod {L V W n : ℕ} (hL : 1 ≤ L) {a : Fin n → ℕ} (cov : BlockCover L V W a)
    (r r' : Fin L) :
    (classSum L a r : ZMod V) - (classSum L a r' : ZMod V) =
      (W : ZMod V) * ((classSum L cov.f r : ZMod V) - (classSum L cov.f r' : ZMod V)) := by
  have hr := congrArg (Nat.cast (R := ZMod V)) (classSum_eq hL cov r)
  have hr' := congrArg (Nat.cast (R := ZMod V)) (classSum_eq hL cov r')
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero] at hr hr'
  rw [hr, hr']
  ring

/-- **Corollary 1 (`cor:modV`, integer congruence form)**:
`Σ_r - Σ_{r'} ≡ W * (F_r - F_{r'}) (mod V)`. -/
theorem classSum_sub_modEq {L V W n : ℕ} (hL : 1 ≤ L) {a : Fin n → ℕ} (cov : BlockCover L V W a)
    (r r' : Fin L) :
    ((classSum L a r : ℤ) - (classSum L a r' : ℤ)) ≡
      (W : ℤ) * ((classSum L cov.f r : ℤ) - (classSum L cov.f r' : ℤ)) [ZMOD (V : ℤ)] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  exact classSum_sub_zmod hL cov r r'

/-! ### Lemma 2 (`lem:elim`, fold telescoping) and Remark 1 -/

private def partialFold (L : ℕ) (b : ℤ) {n : ℕ} (a : Fin n → ℕ) (k : ℕ) : Fin n → ℤ :=
  (List.range k).foldl (foldStep L b) (fun j ↦ (a j : ℤ))

private theorem partialFold_zero (L : ℕ) (b : ℤ) {n : ℕ} (a : Fin n → ℕ) :
    partialFold L b a 0 = fun j ↦ (a j : ℤ) := rfl

private theorem partialFold_succ (L : ℕ) (b : ℤ) {n : ℕ} (a : Fin n → ℕ) (k : ℕ) :
    partialFold L b a (k + 1) = foldStep L b (partialFold L b a k) k := by
  unfold partialFold
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem partialFold_spec {L n : ℕ} (hL : 1 ≤ L) (b : ℤ) (a : Fin n → ℕ)
    (k : ℕ) (hk : k + L ≤ n) :
    (∀ j : Fin n, j.1 < k + L →
      partialFold L b a k j =
        (∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ m.1 ≤ j.1 ∧ m.1 % L = j.1 % L), (a m : ℤ)) -
          ((j.1 / L : ℕ) : ℤ) * b) ∧
    (∀ j : Fin n, k + L ≤ j.1 → partialFold L b a k j = (a j : ℤ)) := by
  induction k with
  | zero =>
    constructor
    · intro j hj
      rw [partialFold_zero]
      have hdiv : j.1 / L = 0 := Nat.div_eq_of_lt (by omega)
      have hfilt : Finset.univ.filter (fun m : Fin n ↦ m.1 ≤ j.1 ∧ m.1 % L = j.1 % L) = {j} := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hmj, hmod⟩
          ext
          rw [Nat.mod_eq_of_lt (by omega : m.1 < L), Nat.mod_eq_of_lt (by omega : j.1 < L)] at hmod
          exact hmod
        · rintro rfl
          exact ⟨le_rfl, rfl⟩
      rw [hfilt, Finset.sum_singleton, hdiv]
      simp
    · intro j _
      rfl
  | succ k ih =>
    obtain ⟨ih_lt, ih_ge⟩ := ih (by omega)
    constructor
    · intro j hj
      rw [partialFold_succ, foldStep_apply]
      by_cases hjk : k + L = j.1
      · have hkn : k < n := by omega
        simp only [hjk, hkn, and_self, ↓reduceDIte]
        have h1 : partialFold L b a k j = (a j : ℤ) := ih_ge j (by omega)
        have h2 : partialFold L b a k ⟨k, hkn⟩ =
            (∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ m.1 ≤ k ∧ m.1 % L = k % L), (a m : ℤ)) -
              ((k / L : ℕ) : ℤ) * b := ih_lt ⟨k, hkn⟩ (by dsimp only; omega)
        rw [h1, h2]
        have hmod_eq : j.1 % L = k % L := by rw [← hjk, Nat.add_mod_right]
        have hdiv_eq : j.1 / L = k / L + 1 := by
          rw [← hjk, Nat.add_div_right _ (by omega)]
        have hfilt_eq :
            Finset.univ.filter (fun m : Fin n ↦ m.1 ≤ j.1 ∧ m.1 % L = j.1 % L) =
              insert j (Finset.univ.filter (fun m : Fin n ↦ m.1 ≤ k ∧ m.1 % L = k % L)) := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨hmj, hmod⟩
            by_cases hmeq : m = j
            · exact Or.inl hmeq
            · right
              refine ⟨?_, by rw [← hmod_eq]; exact hmod⟩
              by_contra hgt
              have hlt2 : m.1 < k + L := by
                have : m.1 ≠ j.1 := fun h ↦ hmeq (Fin.ext h)
                omega
              have heq := eq_of_mod_eq_of_dist_lt (hmod.trans hmod_eq) hlt2 (by omega)
              omega
          · rintro (rfl | ⟨hmk, hmod⟩)
            · exact ⟨le_rfl, rfl⟩
            · exact ⟨by omega, by rw [hmod_eq]; exact hmod⟩
        have hnotmem : j ∉ Finset.univ.filter (fun m : Fin n ↦ m.1 ≤ k ∧ m.1 % L = k % L) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        rw [hfilt_eq, Finset.sum_insert hnotmem, hdiv_eq]
        push_cast
        ring
      · have hnot : ¬ (k + L = j.1 ∧ k < n) := fun h ↦ hjk h.1
        simp only [hnot, ↓reduceDIte]
        exact ih_lt j (by omega)
    · intro j hj
      rw [partialFold_succ, foldStep_apply]
      have hnot : ¬ (k + L = j.1 ∧ k < n) := by omega
      simp only [hnot, ↓reduceDIte]
      exact ih_ge j (by omega)

/-- Exact identity for `foldArraySub` on each of the last `L` columns `c⋆ ≥ n - L`:
`y[c⋆] = Σ_{c⋆ mod L} - (c⋆ / L) * b`. -/
theorem foldArraySub_eq_classSum_sub {L n : ℕ} (hL : 1 ≤ L) (hn : L ≤ n) (b : ℤ)
    (a : Fin n → ℕ) (c : Fin n) (hc : n - L ≤ c.1) :
    foldArraySub L b a c =
      (classSum L a ⟨c.1 % L, Nat.mod_lt _ (by omega)⟩ : ℤ) - ((c.1 / L : ℕ) : ℤ) * b := by
  have hspec := (partialFold_spec hL b a (n - L) (by omega)).1 c (by omega)
  have hfold : foldArraySub L b a c = partialFold L b a (n - L) c := by
    rw [foldArraySub_eq_foldl]; rfl
  rw [hfold, hspec]
  congr 1
  rw [classSum_eq_sum, int_cast_sum]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact fun h ↦ h.2
  · intro hmod
    refine ⟨?_, hmod⟩
    by_contra hgt
    have heq := eq_of_mod_eq_of_dist_lt hmod (by omega) (by omega)
    omega

/-- **Lemma 2 (`lem:elim`, exact equality for `b = 0`)**: after the fold loop of Algorithm 1,
for each of the last `L` columns `c⋆ ∈ {n - L, ..., n - 1}`, `y[c⋆] = Σ_{c⋆ mod L}`. -/
theorem foldArray_eq_classSum {L n : ℕ} (hL : 1 ≤ L) (hn : L ≤ n) (a : Fin n → ℕ)
    (c : Fin n) (hc : n - L ≤ c.1) :
    foldArray L a c = (classSum L a ⟨c.1 % L, Nat.mod_lt _ (by omega)⟩ : ℤ) := by
  rw [foldArray_eq_foldArraySub, foldArraySub_eq_classSum_sub hL hn 0 a c hc]
  ring

/-- **Lemma 2 (`lem:elim`) and Remark 1 (modular congruence)**: for any modular offset `b`
with `V ∣ b`, `y[c⋆] ≡ Σ_{c⋆ mod L} (mod V)` for each of the last `L` columns. -/
theorem foldArraySub_modEq_classSum {L V n : ℕ} (hL : 1 ≤ L) (hn : L ≤ n) {b : ℤ}
    (hb : (V : ℤ) ∣ b) (a : Fin n → ℕ) (c : Fin n) (hc : n - L ≤ c.1) :
    foldArraySub L b a c ≡
      (classSum L a ⟨c.1 % L, Nat.mod_lt _ (by omega)⟩ : ℤ) [ZMOD (V : ℤ)] := by
  rw [foldArraySub_eq_classSum_sub hL hn b a c hc]
  rcases hb with ⟨q, rfl⟩
  rw [Int.modEq_iff_dvd]
  refine ⟨((c.1 / L : ℕ) : ℤ) * q, ?_⟩
  ring

/-! ### Proposition 1 (`prop:lb`) and Remark 1 -/

private theorem tailClass_bijective {L n : ℕ} (hL : 1 ≤ L) (hn : L ≤ n) :
    Function.Bijective
      (fun c : Fin L ↦ (⟨(n - (c.1 + 1)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L)) := by
  refine (Finite.injective_iff_bijective).1 ?_
  intro c₁ c₂ h
  have hmod : (n - (c₁.1 + 1)) % L = (n - (c₂.1 + 1)) % L := congrArg Fin.val h
  have heq : n - (c₁.1 + 1) = n - (c₂.1 + 1) :=
    eq_of_mod_eq_of_dist_lt hmod (by omega) (by omega)
  ext
  omega

private theorem tailReachSub_eq_minClassWCost {L V W n : ℕ} (hL : 1 ≤ L) (hV : 1 ≤ V)
    (hn : L ≤ n) {b : ℤ} (hb : (V : ℤ) ∣ b) (a : Fin n → ℕ) (c : Fin L) (r : Fin V) :
    tailReachSub L V W b hn a c r =
      minClassWCost L V W a ⟨(n - (c.1 + 1)) % L, Nat.mod_lt _ (by omega)⟩ (r.1 : ZMod V) := by
  let cstar : Fin n := ⟨n - (c.1 + 1), by omega⟩
  let cls : Fin L := ⟨cstar.1 % L, Nat.mod_lt _ (by omega)⟩
  have hfold : (foldArraySub L b a cstar : ZMod V) = (classSum L a cls : ZMod V) := by
    rw [← Int.cast_natCast (R := ZMod V), ZMod.intCast_eq_intCast_iff]
    exact foldArraySub_modEq_classSum hL hn hb a cstar (by simp [cstar]; omega)
  have hshift : (residueShift V W : ZMod V) = - (W : ZMod V) := residueShift_zmod V W
  have hcond : ∀ m : Fin V,
      ((foldArraySub L b a cstar + residueShift V W * (m.1 : ℤ)) % (V : ℤ) = (r.1 : ℤ)) ↔
        ((classSum L a cls : ZMod V) - (r.1 : ZMod V) = (W : ZMod V) * (m.1 : ZMod V)) := by
    intro m
    have hmod_iff :
        (foldArraySub L b a cstar + residueShift V W * (m.1 : ℤ)) % (V : ℤ) = (r.1 : ℤ) ↔
          (foldArraySub L b a cstar + residueShift V W * (m.1 : ℤ)) ≡ (r.1 : ℤ) [ZMOD (V : ℤ)] := by
      constructor
      · intro h
        rw [Int.ModEq, h, Int.emod_eq_of_lt (by omega) (by exact_mod_cast r.2)]
      · intro h
        rw [Int.ModEq] at h
        rw [h, Int.emod_eq_of_lt (by omega) (by exact_mod_cast r.2)]
    rw [hmod_iff, ← ZMod.intCast_eq_intCast_iff]
    push_cast
    rw [hfold, hshift]
    constructor <;> intro h <;> linear_combination h
  apply le_antisymm
  · rw [le_minClassWCost_iff]
    intro f hf
    let m : Fin V := ⟨f % V, Nat.mod_lt _ (by omega)⟩
    have hm_cast : (m.1 : ZMod V) = (f : ZMod V) := by
      simp [m, ZMod.natCast_mod]
    have hm_ok :
        (foldArraySub L b a cstar + residueShift V W * (m.1 : ℤ)) % (V : ℤ) = (r.1 : ℤ) := by
      rw [hcond m, hm_cast]
      exact hf
    exact le_trans (tailReachSub_le_of_eq b hn a c r m hm_ok)
      (Nat.cast_le.2 (Nat.mod_le f V))
  · rw [le_tailReachSub_iff]
    intro m hm
    exact minClassWCost_le_of_eq ((hcond m).1 hm)

/-- **Proposition 1 (`prop:lb`, Remark 1 generalized)**: for any modular offset `b` divisible by
`V`, Algorithm 1 returns `K̂ = min_{τ ∈ ZMod V} ∑_{r=0}^{L-1} F_r^{min}(τ)`. -/
theorem residueBoundSub_eq_classResidueBound {L V W n : ℕ} (hL : 1 ≤ L) (hV : 1 ≤ V)
    (hn : L ≤ n) {b : ℤ} (hb : (V : ℤ) ∣ b) (a : Fin n → ℕ) :
    residueBoundSub L V W b hn a = classResidueBound L V W a := by
  have : NeZero V := ⟨by omega⟩
  let eL : Fin L ≃ Fin L := Equiv.ofBijective _ (tailClass_bijective hL hn)
  rw [residueBoundSub_eq_iInf]
  have hsum : ∀ r : Fin V,
      ∑ c : Fin L, tailReachSub L V W b hn a c r =
        ∑ cls : Fin L, minClassWCost L V W a cls (r.1 : ZMod V) := by
    intro r
    calc ∑ c : Fin L, tailReachSub L V W b hn a c r
        = ∑ c : Fin L, minClassWCost L V W a (eL c) (r.1 : ZMod V) :=
          Finset.sum_congr rfl fun c _ ↦ tailReachSub_eq_minClassWCost hL hV hn hb a c r
      _ = ∑ cls : Fin L, minClassWCost L V W a cls (r.1 : ZMod V) :=
          Equiv.sum_comp eL (fun cls ↦ minClassWCost L V W a cls (r.1 : ZMod V))
  simp_rw [hsum]
  apply le_antisymm
  · rw [le_classResidueBound_iff]
    intro τ
    let r : Fin V := ⟨τ.val, ZMod.val_lt τ⟩
    have hr : (r.1 : ZMod V) = τ := ZMod.natCast_zmod_val τ
    simpa only [hr] using iInf_le (fun r : Fin V ↦
      ∑ cls : Fin L, minClassWCost L V W a cls (r.1 : ZMod V)) r
  · refine le_iInf fun r ↦ ?_
    exact classResidueBound_le_sum a (r.1 : ZMod V)

/-- **Remark 1 (modular subtraction invariance)**: subtracting any multiple `b` of `V` in the fold
loop does not change Algorithm 1's output. -/
theorem residueBoundSub_eq_residueBound {L V W n : ℕ} (hL : 1 ≤ L) (hV : 1 ≤ V)
    (hn : L ≤ n) {b : ℤ} (hb : (V : ℤ) ∣ b) (a : Fin n → ℕ) :
    residueBoundSub L V W b hn a = residueBound L V W hn a := by
  rw [residueBound_eq_residueBoundSub,
    residueBoundSub_eq_classResidueBound hL hV hn hb a,
    residueBoundSub_eq_classResidueBound hL hV hn (dvd_zero _) a]

/-- **Proposition 1 (`prop:lb`, first part)**: Algorithm 1 returns
`K̂ = min_{τ ∈ ZMod V} ∑_{r=0}^{L-1} F_r^{min}(τ)`. -/
theorem residueBound_eq_classResidueBound {L V W n : ℕ} (hL : 1 ≤ L) (hV : 1 ≤ V)
    (hn : L ≤ n) (a : Fin n → ℕ) :
    residueBound L V W hn a = classResidueBound L V W a := by
  rw [residueBound_eq_residueBoundSub]
  exact residueBoundSub_eq_classResidueBound hL hV hn (dvd_zero _) a

/-- Partition of a sum over `Fin n` into mod-`L` class sums. -/
theorem sum_classSum_eq {L n : ℕ} (hL : 1 ≤ L) (f : Fin n → ℕ) :
    ∑ r : Fin L, classSum L f r = ∑ c : Fin n, f c := by
  simp_rw [classSum_eq_sum]
  symm
  refine Finset.sum_fiberwise_of_maps_to (g := fun c : Fin n ↦
    (⟨c.1 % L, Nat.mod_lt _ (by omega)⟩ : Fin L)) (fun _ _ ↦ Finset.mem_univ _) f |>.symm.trans ?_
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext c
  simp [Fin.ext_iff]

/-- **Proposition 1 (`prop:lb`, class-sum lower bound for all `n`)**:
`classResidueBound L V W a ≤ optCost L V W a`. -/
theorem classResidueBound_le_optCost {L V W n : ℕ} (hL : 1 ≤ L) (a : Fin n → ℕ) :
    classResidueBound L V W a ≤ optCost L V W a := by
  rw [le_optCost_iff]
  intro cov
  let τ : ZMod V := (cov.totalHoriz : ZMod V)
  refine le_trans (classResidueBound_le_sum a τ) ?_
  have hle : ∀ r : Fin L, minClassWCost L V W a r τ ≤ (classSum L cov.f r : ENat) := by
    intro r
    refine minClassWCost_le_of_eq ?_
    have hEq := congrArg (Nat.cast (R := ZMod V)) (classSum_eq hL cov r)
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero] at hEq
    dsimp only [τ]
    rw [hEq]
    ring
  calc ∑ r : Fin L, minClassWCost L V W a r τ
      ≤ ∑ r : Fin L, (classSum L cov.f r : ENat) := Finset.sum_le_sum fun r _ ↦ hle r
    _ = ((∑ r : Fin L, classSum L cov.f r : ℕ) : ENat) := (enat_cast_sum _ _).symm
    _ = (cov.wCost : ENat) := by
      rw [BlockCover.wCost_eq_sum, sum_classSum_eq hL cov.f]

/-- **Proposition 1 (`prop:lb`, Algorithm 1 lower bound)**:
Algorithm 1's output `K̂` never exceeds the optimal `W`-block count `K⋆`. -/
theorem residueBound_le_optCost {L V W n : ℕ} (hL : 1 ≤ L) (hV : 1 ≤ V)
    (hn : L ≤ n) (a : Fin n → ℕ) :
    residueBound L V W hn a ≤ optCost L V W a := by
  rw [residueBound_eq_classResidueBound hL hV hn a]
  exact classResidueBound_le_optCost hL a

/-! ### Running-example cost table for `(L, V, W) = (3, 6, 4)` (Section 2, lines 163–165) -/

/-- For `(V, W) = (6, 4)`, `g(R) = 0` whenever `R ≥ 0` and `R ≡ 0 (mod 6)`. -/
theorem colCost_364_mod0 {R : ℤ} (hR : 0 ≤ R) (hmod : R % 6 = 0) :
    colCost 6 4 R = 0 := by
  apply le_antisymm _ bot_le
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hmod
  have hk_nn : 0 ≤ k := by omega
  refine colCost_le_of_eq (s := k.toNat) (f := 0) ?_
  have hkt : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk_nn
  omega

/-- For `(V, W) = (6, 4)`, `g(R) = 1` whenever `R ≥ 4` and `R ≡ 4 (mod 6)`. -/
theorem colCost_364_mod4 {R : ℤ} (hR : 4 ≤ R) (hmod : R % 6 = 4) :
    colCost 6 4 R = 1 := by
  apply le_antisymm
  · obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero (show (R - 4) % 6 = 0 by omega)
    have hk_nn : 0 ≤ k := by omega
    refine colCost_le_of_eq (s := k.toNat) (f := 1) ?_
    have hkt : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk_nn
    omega
  · rw [le_colCost_iff]
    rintro f ⟨s, hs⟩
    rcases Nat.eq_zero_or_pos f with rfl | hpos
    · omega
    · exact Nat.cast_le.2 hpos

/-- For `(V, W) = (6, 4)`, `g(R) = 2` whenever `R ≥ 8` and `R ≡ 2 (mod 6)`. -/
theorem colCost_364_mod2 {R : ℤ} (hR : 8 ≤ R) (hmod : R % 6 = 2) :
    colCost 6 4 R = 2 := by
  apply le_antisymm
  · obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero (show (R - 8) % 6 = 0 by omega)
    have hk_nn : 0 ≤ k := by omega
    refine colCost_le_of_eq (s := k.toNat) (f := 2) ?_
    have hkt : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk_nn
    omega
  · rw [le_colCost_iff]
    rintro f ⟨s, hs⟩
    have hf2 : 2 ≤ f := by omega
    exact Nat.cast_le.2 hf2

/-- For `(V, W) = (6, 4)`, `g(2) = ⊤` (infeasible). -/
theorem colCost_364_two : colCost 6 4 2 = ⊤ := by
  rw [colCost_eq_top_iff]
  intro s f hs
  omega

/-- For `(V, W) = (6, 4)`, every odd residual `R` is infeasible (`g(R) = ⊤`). -/
theorem colCost_364_odd {R : ℤ} (hodd : R % 2 ≠ 0) : colCost 6 4 R = ⊤ := by
  rw [colCost_eq_top_iff]
  intro s f hs
  omega

/-- For `(V, W) = (6, 4)`, `R = 2` is the unique nonnegative even infeasible residual
(Section 2, lines 163–165). -/
theorem colCost_364_even_infeasible_iff {R : ℤ} (hR : 0 ≤ R) (heven : R % 2 = 0) :
    colCost 6 4 R = ⊤ ↔ R = 2 := by
  constructor
  · intro htop
    have hcases : R % 6 = 0 ∨ R % 6 = 2 ∨ R % 6 = 4 := by omega
    rcases hcases with h0 | h2 | h4
    · rw [colCost_364_mod0 hR h0] at htop
      exact absurd htop (ENat.natCast_ne_top 0)
    · by_contra hne
      have h8 : 8 ≤ R := by omega
      rw [colCost_364_mod2 h8 h2] at htop
      exact absurd htop (ENat.natCast_ne_top 2)
    · have h4le : 4 ≤ R := by omega
      rw [colCost_364_mod4 h4le h4] at htop
      exact absurd htop (ENat.natCast_ne_top 1)
  · rintro rfl
    exact colCost_364_two

end Papers.arxiv_2607_23460
