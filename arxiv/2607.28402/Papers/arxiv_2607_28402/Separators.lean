module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhong Nie, Wei Zi, "Nearly optimal
   quantum circuits for Boolean oracles", arXiv:2607.28402, https://arxiv.org/abs/2607.28402.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28402.LinearHash
import PaperLib.InformationTheory.Coding.SpherePacking
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-Hash Subset Separators & Varshamov–Gilbert Codes (`arXiv:2607.28402`, §6.1)

This module formalizes Section 6.1 of `arXiv:2607.28402`:

* `lem_hash_separator` (`lem:hash_separator`, `main.tex:448-455`)
* `exists_good_binary_linear_code` (via `TauCeti.LinearCode.exists_linearCode_varshamov_gilbert`)
* `lem_hash_separator_improved` (`lem:hash_separator_improved`, `main.tex:458-467`)
-/

public section

namespace Papers.arxiv_2607_28402

open Finset

/-! ### Subset-separating linear hash families (`lem:hash_separator`, `main.tex:448-455`) -/

/-- Exact collision count for a fixed pair `x ≠ y`: exactly `|M| / 2^r` linear maps `A : 𝔽₂ⁿ → 𝔽₂ʳ`
satisfy `linearHash A x = linearHash A y`. -/
private theorem card_filter_linearHash_eq {n r : ℕ} {x y : Fin n → Bool} (hxy : x ≠ y) :
    (Finset.univ.filter fun A : Fin r → Fin n → Bool => linearHash A x = linearHash A y).card *
      2 ^ r = Fintype.card (Fin r → Fin n → Bool) := by
  have hdiff : ∃ i₀ : Fin n, x i₀ ≠ y i₀ := by
    by_contra h; push Not at h; exact hxy (funext h)
  obtain ⟨i₀, hi₀⟩ := hdiff
  let z : Fin n → Bool := fun j => xor (x j) (y j)
  have hzi₀ : z i₀ = true := by
    dsimp only [z]; cases hx : x i₀ <;> cases hy : y i₀ <;> simp_all
  -- Bijection `(bad matrices) × (Fin r → Bool) ≃ all matrices`: shift column `i₀` by `v`.
  let S := Finset.univ.filter fun A : Fin r → Fin n → Bool => linearHash A x = linearHash A y
  have hcard_prod : (S ×ˢ (Finset.univ : Finset (Fin r → Bool))).card =
      Fintype.card (Fin r → Fin n → Bool) := by
    refine Finset.card_bij
      (fun p _ => fun row col => if col = i₀ then xor (p.1 row col) (p.2 row) else p.1 row col)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ |>.trans (by simp)
    · intro p1 hp1 p2 hp2 heq
      have hcol : ∀ row, p1.2 row = p2.2 row := by
        intro row
        have hlin : ∀ (p : (Fin r → Fin n → Bool) × (Fin r → Bool)), p.1 ∈ S →
            linearHash (fun row col =>
              if col = i₀ then xor (p.1 row col) (p.2 row) else p.1 row col) z row = p.2 row := by
          intro p hp
          have hxy_eq : linearHash p.1 z row = false := by
            have h0 : linearHash p.1 x = linearHash p.1 y := (Finset.mem_filter.mp hp).2
            have h1 := congrFun (linearHash_xor p.1 x y) row
            change linearHash p.1 z row = xor (linearHash p.1 x row) (linearHash p.1 y row) at h1
            rw [h1, h0, Bool.xor_self]
          apply boolZ2_injective
          rw [linearHash_apply, boolZ2_finXor]
          rw [linearHash_apply] at hxy_eq
          have hxy_z2 : (∑ j : Fin n, boolZ2 (p.1 row j && z j)) = 0 := by
            rw [← boolZ2_finXor, hxy_eq, boolZ2_false_eq]
          have hsplit : (∑ j : Fin n, boolZ2
                ((if j = i₀ then xor (p.1 row j) (p.2 row) else p.1 row j) && z j)) =
              (∑ j : Fin n, boolZ2 (p.1 row j && z j)) + boolZ2 (p.2 row) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
            have hrest : ∑ j ∈ Finset.univ.erase i₀,
                  boolZ2 ((if j = i₀ then xor (p.1 row j) (p.2 row) else p.1 row j) && z j) =
                ∑ j ∈ Finset.univ.erase i₀, boolZ2 (p.1 row j && z j) := by
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
            rw [hrest, ite_eq_left rfl, hzi₀, Bool.and_true, Bool.and_true, boolZ2_xor]
            ring
          rw [hsplit, hxy_z2, zero_add]
        have h1 := hlin p1 (Finset.mem_product.mp hp1).1
        have h2 := hlin p2 (Finset.mem_product.mp hp2).1
        rw [heq] at h1; exact h1.symm.trans h2
      have hv : p1.2 = p2.2 := funext hcol
      refine Prod.ext (funext fun row => funext fun col => ?_) hv
      have hrc := congrFun (congrFun heq row) col
      by_cases hc : col = i₀
      · rw [ite_eq_left hc, ite_eq_left hc, hv] at hrc
        cases h1 : p1.1 row col <;> cases h2 : p2.1 row col <;> cases p2.2 row <;> simp_all
      · rw [ite_eq_right hc, ite_eq_right hc] at hrc; exact hrc
    · intro B _
      let v : Fin r → Bool := linearHash B z
      let A : Fin r → Fin n → Bool := fun row col =>
        if col = i₀ then xor (B row col) (v row) else B row col
      have hA_in : A ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        suffices hAz : linearHash A z = fun _ => false by
          funext row
          have h1 := congrFun (linearHash_xor A x y) row
          change linearHash A z row = xor (linearHash A x row) (linearHash A y row) at h1
          have h2 : xor (linearHash A x row) (linearHash A y row) = false := by
            rw [← h1, hAz]
          cases ha : linearHash A x row <;> cases hb : linearHash A y row <;> simp_all
        funext row; apply boolZ2_injective
        rw [linearHash_apply, boolZ2_finXor, boolZ2_false_eq]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hrest : ∑ j ∈ Finset.univ.erase i₀, boolZ2 (A row j && z j) =
            ∑ j ∈ Finset.univ.erase i₀, boolZ2 (B row j && z j) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          dsimp only [A]; rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
        have hBsum : boolZ2 (v row) =
            boolZ2 (B row i₀ && z i₀) + ∑ j ∈ Finset.univ.erase i₀, boolZ2 (B row j && z j) := by
          dsimp only [v]
          rw [linearHash_apply, boolZ2_finXor, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        rw [hrest]; dsimp only [A]
        rw [ite_eq_left rfl, hzi₀, Bool.and_true, boolZ2_xor]
        have hBsum' : boolZ2 (v row) =
            boolZ2 (B row i₀) + ∑ j ∈ Finset.univ.erase i₀, boolZ2 (B row j && z j) := by
          simpa [hzi₀] using hBsum
        rw [hBsum']
        have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
        have hr : boolZ2 (B row i₀) +
              (boolZ2 (B row i₀) + ∑ j ∈ Finset.univ.erase i₀, boolZ2 (B row j && z j)) +
              ∑ j ∈ Finset.univ.erase i₀, boolZ2 (B row j && z j) =
            (boolZ2 (B row i₀) + boolZ2 (B row i₀)) +
              ((∑ j ∈ Finset.univ.erase i₀, boolZ2 (B row j && z j)) +
                ∑ j ∈ Finset.univ.erase i₀, boolZ2 (B row j && z j)) := by ring
        rw [hr, h2, h2, add_zero]
      refine ⟨(A, v), Finset.mem_product.mpr ⟨hA_in, Finset.mem_univ _⟩, ?_⟩
      funext row col; dsimp only [A]
      by_cases hc : col = i₀
      · rw [ite_eq_left hc, ite_eq_left hc, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · rw [ite_eq_right hc, ite_eq_right hc]
  rw [Finset.card_product, Finset.card_univ] at hcard_prod
  simpa [S] using hcard_prod

/-- **Lemma (`lem:hash_separator`, `main.tex:448-455`)**:
For any subset `X ⊆ {0, 1}^n` of size `d = X.card`, setting `κ = n + 1` and
`r = ⌈log₂ d⌉ + 1`, there exist `κ` linear maps `h_1, …, h_κ : 𝔽₂ⁿ → 𝔽₂ʳ` that separate `X`:
for all `x ∈ {0, 1}^n`, `x ∈ X` iff `h_j(x) ∈ h_j(X)` for every `j`. -/
theorem lem_hash_separator {n : ℕ} (X : Finset (Fin n → Bool)) :
    let κ := n + 1
    let r := Nat.clog 2 X.card + 1
    ∃ H : Fin κ → Fin r → Fin n → Bool,
      ∀ x : Fin n → Bool,
        (∀ j : Fin κ, ∃ y ∈ X, linearHash (H j) x = linearHash (H j) y) ↔ x ∈ X := by
  intro κ r
  let M := Fin r → Fin n → Bool
  have h2r : 2 * X.card ≤ 2 ^ r := by
    have h1 : X.card ≤ 2 ^ Nat.clog 2 X.card := Nat.le_pow_clog (by omega) X.card
    dsimp only [r]; rw [pow_succ]; omega
  -- For a fixed `x ∉ X`, at most half of `M` collides `x` with some `y ∈ X`.
  have hOne : ∀ x : Fin n → Bool, x ∉ X →
      2 * (Finset.univ.filter fun A : M => ∃ y ∈ X, linearHash A x = linearHash A y).card ≤
        Fintype.card M := by
    intro x hx
    let Sx := Finset.univ.filter fun A : M => ∃ y ∈ X, linearHash A x = linearHash A y
    have hsub : Sx ⊆ X.biUnion fun y =>
        Finset.univ.filter fun A : M => linearHash A x = linearHash A y := by
      intro A hA
      rcases (Finset.mem_filter.mp hA).2 with ⟨y, hy, heq⟩
      exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
    have hcard_mul : Sx.card * 2 ^ r ≤ X.card * Fintype.card M := by
      calc Sx.card * 2 ^ r
          ≤ (X.biUnion fun y =>
              Finset.univ.filter fun A : M => linearHash A x = linearHash A y).card * 2 ^ r :=
            Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
        _ ≤ (∑ y ∈ X, (Finset.univ.filter fun A : M =>
              linearHash A x = linearHash A y).card) * 2 ^ r :=
            Nat.mul_le_mul_right _ Finset.card_biUnion_le
        _ = ∑ y ∈ X, (Finset.univ.filter fun A : M =>
              linearHash A x = linearHash A y).card * 2 ^ r := Finset.sum_mul _ _ _
        _ = ∑ _y ∈ X, Fintype.card M := by
            refine Finset.sum_congr rfl fun y hy => ?_
            have hne : x ≠ y := fun h => hx (h ▸ hy)
            exact card_filter_linearHash_eq hne
        _ = X.card * Fintype.card M := by simp
    have h1 : 2 * Sx.card * 2 ^ r ≤ 2 ^ r * Fintype.card M := by
      calc 2 * Sx.card * 2 ^ r = 2 * (Sx.card * 2 ^ r) := by ring
        _ ≤ 2 * (X.card * Fintype.card M) := Nat.mul_le_mul_left 2 hcard_mul
        _ = (2 * X.card) * Fintype.card M := by ring
        _ ≤ 2 ^ r * Fintype.card M := Nat.mul_le_mul_right _ h2r
    exact Nat.le_of_mul_le_mul_right (by simpa [mul_comm] using h1) (Nat.two_pow_pos r)
  -- Across `κ = n + 1` independent copies, the total bad fraction is `≤ 2^n / 2^(n+1) = 1/2 < 1`.
  let Bad := Finset.univ.filter fun H : Fin κ → M =>
    ∃ x : Fin n → Bool, x ∉ X ∧ ∀ j : Fin κ, ∃ y ∈ X, linearHash (H j) x = linearHash (H j) y
  have hBad_lt : Bad.card < Fintype.card (Fin κ → M) := by
    let Xc := (Finset.univ : Finset (Fin n → Bool)).filter fun x => x ∉ X
    have hsub : Bad ⊆ Xc.biUnion fun x =>
        Finset.univ.filter fun H : Fin κ → M =>
          ∀ j : Fin κ, ∃ y ∈ X, linearHash (H j) x = linearHash (H j) y := by
      intro H hH
      rcases (Finset.mem_filter.mp hH).2 with ⟨x, hx, hall⟩
      exact Finset.mem_biUnion.mpr
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩⟩
    have hpi : ∀ x : Fin n → Bool,
        (Finset.univ.filter fun H : Fin κ → M =>
          ∀ j : Fin κ, ∃ y ∈ X, linearHash (H j) x = linearHash (H j) y).card =
        (Finset.univ.filter fun A : M => ∃ y ∈ X, linearHash A x = linearHash A y).card ^ κ := by
      intro x
      let Sx := Finset.univ.filter fun A : M => ∃ y ∈ X, linearHash A x = linearHash A y
      have heq : (Finset.univ.filter fun H : Fin κ → M =>
            ∀ j : Fin κ, ∃ y ∈ X, linearHash (H j) x = linearHash (H j) y) =
          Fintype.piFinset fun _ : Fin κ => Sx := by
        ext H; simp [Sx, Fintype.mem_piFinset]
      rw [heq, Fintype.card_piFinset_const]
    have hXc_le : Xc.card ≤ 2 ^ n := by
      calc Xc.card ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_filter_le _ _
        _ = 2 ^ n := by simp
    have htot : 2 ^ κ * Bad.card ≤ 2 ^ n * Fintype.card (Fin κ → M) := by
      calc 2 ^ κ * Bad.card
          ≤ 2 ^ κ * (Xc.biUnion fun x => Finset.univ.filter fun H : Fin κ → M =>
              ∀ j : Fin κ, ∃ y ∈ X, linearHash (H j) x = linearHash (H j) y).card :=
            Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
        _ ≤ 2 ^ κ * ∑ x ∈ Xc, (Finset.univ.filter fun H : Fin κ → M =>
              ∀ j : Fin κ, ∃ y ∈ X, linearHash (H j) x = linearHash (H j) y).card :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ x ∈ Xc, 2 ^ κ * (Finset.univ.filter fun A : M =>
              ∃ y ∈ X, linearHash A x = linearHash A y).card ^ κ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by rw [hpi x]
        _ ≤ ∑ _x ∈ Xc, (Fintype.card M) ^ κ := by
            refine Finset.sum_le_sum fun x hx => ?_
            rw [← mul_pow]
            exact Nat.pow_le_pow_left (hOne x (Finset.mem_filter.mp hx).2) κ
        _ = Xc.card * Fintype.card (Fin κ → M) := by
            simp [Fintype.card_pi, Fintype.card_fin]
        _ ≤ 2 ^ n * Fintype.card (Fin κ → M) := Nat.mul_le_mul_right _ hXc_le
    have hMpos : 0 < Fintype.card (Fin κ → M) := Fintype.card_pos
    have h2lt : 2 ^ n < 2 ^ κ := by dsimp only [κ]; rw [pow_succ]; have := Nat.two_pow_pos n; omega
    have hstrict : 2 ^ κ * Bad.card < 2 ^ κ * Fintype.card (Fin κ → M) :=
      lt_of_le_of_lt htot (Nat.mul_lt_mul_of_pos_right h2lt hMpos)
    exact Nat.lt_of_mul_lt_mul_left hstrict
  have hne : Bad ≠ Finset.univ := fun h => by
    rw [h, Finset.card_univ] at hBad_lt; exact lt_irrefl _ hBad_lt
  obtain ⟨H, _, hHnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (by simpa [Finset.card_univ] using hBad_lt : Bad.card < (Finset.univ : Finset (Fin κ → M)).card)
  refine ⟨H, fun x => ⟨fun hall => ?_, fun hx j => ⟨x, hx, rfl⟩⟩⟩
  by_contra hnot
  exact hHnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hnot, hall⟩)

/-! ### Good binary linear codes & low-weight separators (`lem:hash_separator_improved`) -/

/-- Explicit Varshamov–Gilbert linear code `𝔽₂ⁿ → 𝔽₂⁵ⁿ` (`n ≥ 1`) with relative distance
`≥ 1 / 10` (minimum distance `≥ (n + 1) / 2`), derived from
`TauCeti.LinearCode.exists_linearCode_varshamov_gilbert`. -/
theorem exists_good_binary_linear_code (n : ℕ) (hn : 1 ≤ n) :
    ∃ G : Fin (5 * n) → Fin n → Bool,
      ∀ x : Fin n → Bool, x ≠ (fun _ => false) →
        (n + 1) / 2 ≤ rowWeight (linearHash G x) := by
  let d := (n + 1) / 2
  have hd1 : 1 ≤ d := by omega
  have hvg : d = 1 ∨
      TauCeti.hammingBallVolume (Fintype.card (ZMod 2)) (Fintype.card (Fin (5 * n)) - 1) (d - 2) <
        Fintype.card (ZMod 2) ^ (Fintype.card (Fin (5 * n)) - n) := by
    by_cases hd_eq : d = 1
    · exact Or.inl hd_eq
    · right
      rw [ZMod.card 2, Fintype.card_fin]
      let rad := d - 2
      have hrad : 2 * rad ≤ n := by omega
      have h5n_sub : 5 * n - n = 4 * n := by omega
      rw [h5n_sub]
      have hmono : TauCeti.hammingBallVolume 2 (5 * n - 1) rad ≤
          TauCeti.hammingBallVolume 2 (5 * n) rad :=
        TauCeti.hammingBallVolume_mono_length (by omega) rad
      -- Binomial-tail bound: `V_2(5n, rad) * 9^(5n - rad) ≤ (1 + 9)^(5n) = 10^(5n)`.
      have hbin : TauCeti.hammingBallVolume 2 (5 * n) rad * 9 ^ (5 * n - rad) ≤ 10 ^ (5 * n) := by
        rw [TauCeti.hammingBallVolume_def, Finset.sum_mul]
        calc ∑ j ∈ Finset.range (rad + 1), (5 * n).choose j * (2 - 1) ^ j * 9 ^ (5 * n - rad)
            ≤ ∑ j ∈ Finset.range (rad + 1), 1 ^ j * 9 ^ (5 * n - j) * (5 * n).choose j := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hjle : j ≤ rad := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hpow : 9 ^ (5 * n - rad) ≤ 9 ^ (5 * n - j) :=
                Nat.pow_le_pow_right (by omega) (by omega)
              simpa [one_pow, one_mul, mul_comm, mul_left_comm] using
                Nat.mul_le_mul_left ((5 * n).choose j) hpow
          _ ≤ ∑ j ∈ Finset.range (5 * n + 1), 1 ^ j * 9 ^ (5 * n - j) * (5 * n).choose j :=
              Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
          _ = (1 + 9) ^ (5 * n) := (add_pow 1 9 (5 * n)).symm
          _ = 10 ^ (5 * n) := by norm_num
      -- Square and compare `10^10 < 256 * 9^9`:
      have hsq : (TauCeti.hammingBallVolume 2 (5 * n - 1) rad) ^ 2 * 9 ^ (2 * (5 * n - rad)) <
          (2 ^ (4 * n)) ^ 2 * 9 ^ (2 * (5 * n - rad)) := by
        have h1 : (TauCeti.hammingBallVolume 2 (5 * n - 1) rad) ^ 2 * 9 ^ (2 * (5 * n - rad)) ≤
            (10 ^ 10) ^ n := by
          calc (TauCeti.hammingBallVolume 2 (5 * n - 1) rad) ^ 2 * 9 ^ (2 * (5 * n - rad))
              = (TauCeti.hammingBallVolume 2 (5 * n - 1) rad * 9 ^ (5 * n - rad)) ^ 2 := by
                rw [mul_pow, ← pow_mul, mul_comm 2]
            _ ≤ (TauCeti.hammingBallVolume 2 (5 * n) rad * 9 ^ (5 * n - rad)) ^ 2 :=
                Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hmono) 2
            _ ≤ (10 ^ (5 * n)) ^ 2 := Nat.pow_le_pow_left hbin 2
            _ = (10 ^ 10) ^ n := by rw [← pow_mul, ← pow_mul]; congr 1; ring
        have h2 : (10 ^ 10) ^ n < (256 * 9 ^ 9) ^ n :=
          Nat.pow_lt_pow_left (by norm_num) (by omega)
        have h3 : (256 * 9 ^ 9) ^ n ≤ (2 ^ (4 * n)) ^ 2 * 9 ^ (2 * (5 * n - rad)) := by
          have hpow2 : (256 : ℕ) ^ n = (2 ^ (4 * n)) ^ 2 := by
            calc (256 : ℕ) ^ n = (2 ^ 8) ^ n := by norm_num
              _ = 2 ^ (8 * n) := by rw [← pow_mul]
              _ = (2 ^ (4 * n)) ^ 2 := by rw [← pow_mul]; congr 1; ring
          have hpow9 : (9 ^ 9) ^ n ≤ 9 ^ (2 * (5 * n - rad)) := by
            rw [← pow_mul]
            exact Nat.pow_le_pow_right (by omega) (by omega)
          rw [mul_pow, hpow2]
          exact Nat.mul_le_mul_left _ hpow9
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
      have hlt_sq : (TauCeti.hammingBallVolume 2 (5 * n - 1) rad) ^ 2 < (2 ^ (4 * n)) ^ 2 :=
        Nat.lt_of_mul_lt_mul_right hsq
      by_contra hge
      push Not at hge
      exact not_lt_of_ge (Nat.pow_le_pow_left hge 2) hlt_sq
  obtain ⟨C, hdim, hwt⟩ := TauCeti.LinearCode.exists_linearCode_varshamov_gilbert
    (F := ZMod 2) (ι := Fin (5 * n)) (k := n) (d := d)
    (by simp; omega) hd1 hvg
  let b : Module.Basis (Fin n) (ZMod 2) C := Module.finBasisOfFinrankEq (ZMod 2) C hdim
  let G : Fin (5 * n) → Fin n → Bool := fun i j => decide ((b j : Fin (5 * n) → ZMod 2) i = 1)
  refine ⟨G, fun x hx0 => ?_⟩
  let vC : C := ∑ j : Fin n, boolZ2 (x j) • b j
  have hvC_ne : vC ≠ 0 := by
    intro h0
    have hcoeff : ∀ j : Fin n, boolZ2 (x j) = 0 :=
      (Fintype.linearIndependent_iff.mp b.linearIndependent) (fun j => boolZ2 (x j)) h0
    apply hx0; funext j
    exact boolZ2_injective ((hcoeff j).trans boolZ2_false_eq.symm)
  have hv_ne : (vC : Fin (5 * n) → ZMod 2) ≠ 0 := fun h => hvC_ne (Subtype.ext h)
  have hv_wt : d ≤ hammingNorm (vC : Fin (5 * n) → ZMod 2) := hwt vC vC.2 hv_ne
  have hval : ∀ i : Fin (5 * n),
      boolZ2 (linearHash G x i) = (vC : Fin (5 * n) → ZMod 2) i := fun i => by
    rw [linearHash_apply, boolZ2_finXor]
    have hv_apply : (vC : Fin (5 * n) → ZMod 2) i =
        ∑ j : Fin n, boolZ2 (x j) * (b j : Fin (5 * n) → ZMod 2) i := by
      simp [vC, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hv_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [boolZ2_and, mul_comm]
    congr 1
    have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hz ((b j : Fin (5 * n) → ZMod 2) i) with h | h <;>
      simp [G, h, boolZ2_false_eq, boolZ2_true_eq]
  have hwt_eq : rowWeight (linearHash G x) = hammingNorm (vC : Fin (5 * n) → ZMod 2) := by
    rw [rowWeight_eq]
    unfold hammingNorm
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hval i]
    cases linearHash G x i <;> simp [boolZ2_false_eq, boolZ2_true_eq]
  rw [hwt_eq]; exact hv_wt

/-- Helper: parity vector of a `w`-tuple of coordinate indices `p : Fin w → Fin l`. -/
private def tupleRow {l w : ℕ} (p : Fin w → Fin l) : Fin l → Bool :=
  fun i => finXor fun s : Fin w => decide (p s = i)

private theorem rowWeight_tupleRow_le {l w : ℕ} (p : Fin w → Fin l) :
    rowWeight (tupleRow p) ≤ w := by
  rw [rowWeight_eq]
  have hsub : (Finset.univ.filter fun i : Fin l => tupleRow p i = true) ⊆
      Finset.univ.image p := by
    intro i hi
    have ht : tupleRow p i = true := (Finset.mem_filter.mp hi).2
    by_contra hnot
    have hall : ∀ s : Fin w, decide (p s = i) = false := fun s => by
      simp only [decide_eq_false_iff_not]
      intro heq; exact hnot (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, heq⟩)
    have h0 : tupleRow p i = false := by
      unfold tupleRow
      apply boolZ2_injective
      rw [boolZ2_finXor, boolZ2_false_eq]
      simp [hall, boolZ2_false_eq]
    rw [h0] at ht; exact Bool.false_ne_true ht
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

private theorem tupleRow_dot {l w : ℕ} (p : Fin w → Fin l) (c : Fin l → Bool) :
    (finXor fun i : Fin l => tupleRow p i && c i) = finXor fun s : Fin w => c (p s) := by
  apply boolZ2_injective
  rw [boolZ2_finXor, boolZ2_finXor]
  simp_rw [boolZ2_and, tupleRow, boolZ2_finXor, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hterm : ∀ i : Fin l, boolZ2 (decide (p s = i)) * boolZ2 (c i) =
      if i = p s then boolZ2 (c (p s)) else 0 := fun i => by
    by_cases hi : i = p s
    · subst hi; simp [boolZ2_true_eq]
    · have hne : p s ≠ i := Ne.symm hi
      simp [hi, hne, boolZ2_false_eq]
  simp_rw [hterm]
  simp

/-- Exact bias identity for sampling a row as parity of `w` uniform positions in `Fin l`. -/
private theorem card_tupleRow_orth {l w : ℕ} (c : Fin l → Bool) :
    2 * ((Finset.univ.filter fun p : Fin w → Fin l =>
        (finXor fun i : Fin l => tupleRow p i && c i) = false).card : ℝ) =
      (l : ℝ) ^ w + ((l : ℝ) - 2 * (rowWeight c : ℝ)) ^ w := by
  let sgn : Bool → ℝ := fun b => if b then -1 else 1
  have hsgn_xor : ∀ a b : Bool, sgn (xor a b) = sgn a * sgn b := by
    intro a b; cases a <;> cases b <;> norm_num [sgn]
  have hsgn_finXor : ∀ {m : ℕ} (g : Fin m → Bool), sgn (finXor g) = ∏ s : Fin m, sgn (g s) := by
    intro m; induction m with
    | zero => intro g; simp [finXor_zero, sgn]
    | succ m ih =>
      intro g
      have hfx : finXor g = xor (finXor fun s : Fin m => g s.castSucc) (g (Fin.last m)) := by
        apply boolZ2_injective
        rw [boolZ2_xor, boolZ2_finXor, boolZ2_finXor, Fin.sum_univ_castSucc]
      rw [hfx, hsgn_xor, ih, Fin.prod_univ_castSucc]
  have hsum_sgn : ∑ p : Fin w → Fin l, sgn (finXor fun s : Fin w => c (p s)) =
      ((l : ℝ) - 2 * (rowWeight c : ℝ)) ^ w := by
    simp_rw [hsgn_finXor]
    rw [← Fintype.sum_pow (f := fun i : Fin l => sgn (c i)) (n := w)]
    congr 1
    have h1 : ∑ i : Fin l, sgn (c i) =
        ∑ i : Fin l, (1 - 2 * (if c i = true then (1 : ℝ) else 0)) := by
      refine Finset.sum_congr rfl fun i _ => by cases c i <;> norm_num [sgn]
    rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, rowWeight_eq]
    simp [Finset.sum_boole]
  have hsum_ind : ∑ p : Fin w → Fin l, (1 + sgn (finXor fun s : Fin w => c (p s))) =
      2 * ((Finset.univ.filter fun p : Fin w → Fin l =>
        (finXor fun i : Fin l => tupleRow p i && c i) = false).card : ℝ) := by
    have hpoint : ∀ p : Fin w → Fin l,
        (1 + sgn (finXor fun s : Fin w => c (p s))) =
          if (finXor fun i : Fin l => tupleRow p i && c i) = false then (2 : ℝ) else 0 :=
      fun p => by
      rw [tupleRow_dot]
      cases finXor fun s : Fin w => c (p s) <;> norm_num [sgn]
    simp_rw [hpoint, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]
    ring
  rw [← hsum_ind, Finset.sum_add_distrib, hsum_sgn]
  simp

/-- **Lemma (`lem:hash_separator_improved`, `main.tex:458-467`)**:
Given any binary linear code `G : 𝔽₂ⁿ → 𝔽₂ˡ` with positive relative distance `δ > 0`, for any
subset `X ⊆ {0, 1}^n` of size `d = X.card ≥ 4`, setting `κ = n + 1` and `r = ⌈log₂ d⌉ + 3`,
there exist `κ` matrices `H_1, …, H_κ : 𝔽₂ˡ → 𝔽₂ʳ` of row weight `≤ C_w · log₂(log₂ d)` such that
`h_j = H_j ∘ G` separates `X`. -/
theorem lem_hash_separator_improved (δ : ℝ) (hδ : 0 < δ) :
    ∃ C_w : ℝ, 0 < C_w ∧
      ∀ (n l : ℕ) (G : Fin l → Fin n → Bool), 1 ≤ l →
        (∀ x : Fin n → Bool, x ≠ (fun _ => false) →
          δ * (l : ℝ) ≤ (rowWeight (linearHash G x) : ℝ)) →
        ∀ (X : Finset (Fin n → Bool)), 4 ≤ X.card →
          let κ := n + 1
          let r := Nat.clog 2 X.card + 3
          ∃ H : Fin κ → Fin r → Fin l → Bool,
            (∀ j i, (rowWeight (H j i) : ℝ) ≤
              C_w * Real.logb 2 (Real.logb 2 (X.card : ℝ))) ∧
            ∀ x : Fin n → Bool,
              (∀ j : Fin κ, ∃ y ∈ X,
                linearHash (H j) (linearHash G x) = linearHash (H j) (linearHash G y)) ↔
              x ∈ X := by
  let δ' := min δ (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'_le : δ' ≤ 1 / 2 := min_le_right _ _
  have hδ'_le_δ : δ' ≤ δ := min_le_left _ _
  let α : ℝ := 1 - 2 * δ'
  have hα_nonneg : 0 ≤ α := by dsimp only [α]; linarith
  have hα_lt1 : α < 1 := by dsimp only [α]; linarith
  let C_w : ℝ := if α = 0 then 1 else 6 / (-Real.log α) + 3
  have hCw_pos : 0 < C_w := by
    dsimp only [C_w]
    split_ifs with h0
    · norm_num
    · have hα_pos : 0 < α := lt_of_le_of_ne hα_nonneg (Ne.symm h0)
      have hlog_neg : Real.log α < 0 := Real.log_neg hα_pos hα_lt1
      have : 0 < -Real.log α := by linarith
      positivity
  refine ⟨C_w, hCw_pos, fun n l G hl hG X hX4 => ?_⟩
  intro κ r
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hX_pos : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast (by omega : 0 < X.card)
  have hlogd_ge2 : (2 : ℝ) ≤ Real.logb 2 (X.card : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hX_pos]; norm_num; exact_mod_cast hX4
  have hloglogd_ge1 : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 (X.card : ℝ)) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; norm_num; exact hlogd_ge2
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  -- Choose odd weight `w` so that `α^w ≤ 1 / r` and `w ≤ C_w * log₂(log₂ d)`.
  let w : ℕ := if α = 0 then 1 else 2 * Nat.ceil (Real.log (r : ℝ) / (-Real.log α)) + 1
  have hw_odd : Odd w := by
    dsimp only [w]; split_ifs
    · exact odd_one
    · exact ⟨Nat.ceil (Real.log (r : ℝ) / (-Real.log α)), rfl⟩
  have hαw_le : α ^ w ≤ 1 / (r : ℝ) := by
    dsimp only [w]
    split_ifs with h0
    · rw [h0, pow_one]; positivity
    · have hα_pos : 0 < α := lt_of_le_of_ne hα_nonneg (Ne.symm h0)
      have hlog_neg : Real.log α < 0 := Real.log_neg hα_pos hα_lt1
      have hneg_pos : 0 < -Real.log α := by linarith
      have hw_ge : Real.log (r : ℝ) / (-Real.log α) ≤
          (2 * Nat.ceil (Real.log (r : ℝ) / (-Real.log α)) + 1 : ℕ) := by
        have h1 := Nat.le_ceil (Real.log (r : ℝ) / (-Real.log α))
        push_cast; linarith
      have hw_mul : ((2 * Nat.ceil (Real.log (r : ℝ) / (-Real.log α)) + 1 : ℕ) : ℝ) *
            Real.log α ≤ -Real.log (r : ℝ) := by
        have h2 := (div_le_iff₀ hneg_pos).mp hw_ge
        linarith
      have hpow_exp : α ^ (2 * Nat.ceil (Real.log (r : ℝ) / (-Real.log α)) + 1) =
          Real.exp (((2 * Nat.ceil (Real.log (r : ℝ) / (-Real.log α)) + 1 : ℕ) : ℝ) *
            Real.log α) := by
        rw [Real.exp_nat_mul, Real.exp_log hα_pos]
      rw [hpow_exp]
      calc Real.exp (((2 * Nat.ceil (Real.log (r : ℝ) / (-Real.log α)) + 1 : ℕ) : ℝ) *
              Real.log α)
          ≤ Real.exp (-Real.log (r : ℝ)) := Real.exp_le_exp.mpr hw_mul
        _ = (Real.exp (Real.log (r : ℝ)))⁻¹ := Real.exp_neg _
        _ = 1 / (r : ℝ) := by rw [Real.exp_log hr_pos, one_div]
  have hw_ub : (w : ℝ) ≤ C_w * Real.logb 2 (Real.logb 2 (X.card : ℝ)) := by
    dsimp only [w, C_w]
    split_ifs with h0
    · simpa using hloglogd_ge1
    · have hα_pos : 0 < α := lt_of_le_of_ne hα_nonneg (Ne.symm h0)
      have hlog_neg : Real.log α < 0 := Real.log_neg hα_pos hα_lt1
      have hneg_pos : 0 < -Real.log α := by linarith
      have hr_le : (r : ℝ) ≤ 3 * Real.logb 2 (X.card : ℝ) := by
        have hclog_pos : 0 < Nat.clog 2 X.card := Nat.clog_pos (by omega) (by omega)
        have hlt : 2 ^ (Nat.clog 2 X.card - 1) < X.card := by
          have hnot : ¬ X.card ≤ 2 ^ (Nat.clog 2 X.card - 1) :=
            (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).not.mp (by omega)
          omega
        have hR : ((2 : ℝ) ^ (Nat.clog 2 X.card - 1)) ≤ (X.card : ℝ) := by
          exact_mod_cast le_of_lt hlt
        have hlog : ((Nat.clog 2 X.card - 1 : ℕ) : ℝ) ≤ Real.logb 2 (X.card : ℝ) := by
          rw [Real.le_logb_iff_rpow_le (by norm_num) hX_pos]; exact_mod_cast hR
        have hcast : ((Nat.clog 2 X.card - 1 : ℕ) : ℝ) = (Nat.clog 2 X.card : ℝ) - 1 := by
          rw [Nat.cast_sub hclog_pos, Nat.cast_one]
        have hr_eq : (r : ℝ) = (Nat.clog 2 X.card : ℝ) + 3 := by dsimp only [r]; push_cast; ring
        linarith
      have hlogr_le : Real.log (r : ℝ) ≤ 3 * Real.logb 2 (Real.logb 2 (X.card : ℝ)) := by
        have hlog3_le : Real.log 3 ≤ 2 := by
          have h1 : (3 : ℝ) ≤ Real.exp 2 := by
            have := Real.add_one_le_exp (2 : ℝ); linarith
          calc Real.log 3 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h1
            _ = 2 := Real.log_exp 2
        have hlog2_le : Real.log 2 ≤ 1 := by
          have h1 : (2 : ℝ) ≤ Real.exp 1 := by
            have := Real.add_one_le_exp (1 : ℝ); linarith
          calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h1
            _ = 1 := Real.log_exp 1
        have h1 : Real.log (r : ℝ) ≤ Real.log (3 * Real.logb 2 (X.card : ℝ)) :=
          Real.log_le_log hr_pos hr_le
        rw [Real.log_mul (by norm_num) (by linarith)] at h1
        have h2 : Real.log (Real.logb 2 (X.card : ℝ)) =
            Real.logb 2 (Real.logb 2 (X.card : ℝ)) * Real.log 2 := by
          conv_rhs => rw [Real.logb]
          rw [div_mul_cancel₀ _ (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))]
        rw [h2] at h1
        nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      have hceil_le : (Nat.ceil (Real.log (r : ℝ) / (-Real.log α)) : ℝ) ≤
          Real.log (r : ℝ) / (-Real.log α) + 1 := by
        have hnn : 0 ≤ Real.log (r : ℝ) / (-Real.log α) := by
          have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
          have := Real.log_nonneg this
          positivity
        exact le_of_lt (Nat.ceil_lt_add_one hnn)
      have hdiv_le : Real.log (r : ℝ) / (-Real.log α) ≤
          3 * Real.logb 2 (Real.logb 2 (X.card : ℝ)) / (-Real.log α) :=
        div_le_div_of_nonneg_right hlogr_le (le_of_lt hneg_pos)
      have h6 : 2 * (3 * Real.logb 2 (Real.logb 2 (X.card : ℝ)) / (-Real.log α)) =
          (6 / (-Real.log α)) * Real.logb 2 (Real.logb 2 (X.card : ℝ)) := by ring
      push_cast
      nlinarith
  -- Sample `P : Fin κ → Fin r → Fin w → Fin l` uniformly; matrix `H P j i := tupleRow (P j i)`.
  let OneRow := Fin w → Fin l
  let OneMat := Fin r → OneRow
  have : Nonempty (Fin l) := ⟨⟨0, by omega⟩⟩
  have hOneRow_pos : (0 : ℝ) < (Fintype.card OneRow : ℝ) := by exact_mod_cast Fintype.card_pos
  have hOneMat_pos : (0 : ℝ) < (Fintype.card OneMat : ℝ) := by exact_mod_cast Fintype.card_pos
  have hOneRow_card : (Fintype.card OneRow : ℝ) = (l : ℝ) ^ w := by
    simp [OneRow]
  have hOneMat_card : (Fintype.card OneMat : ℝ) = ((l : ℝ) ^ w) ^ r := by
    simp [OneMat, OneRow]
  -- Single-row collision probability for `x ≠ y`: `≤ (1 + 1 / r) / 2`.
  have hRowCol : ∀ {x y : Fin n → Bool}, x ≠ y →
      ((Finset.univ.filter fun p : OneRow =>
        (finXor fun i : Fin l => tupleRow p i && linearHash G x i) =
          (finXor fun i : Fin l => tupleRow p i && linearHash G y i)).card : ℝ) ≤
      ((1 + 1 / (r : ℝ)) / 2) * (Fintype.card OneRow : ℝ) := by
    intro x y hxy
    let z : Fin n → Bool := fun j => xor (x j) (y j)
    have hz_ne : z ≠ (fun _ => false) := by
      intro h0; apply hxy; funext j
      have hj := congrFun h0 j; dsimp only [z] at hj
      cases hx : x j <;> cases hy : y j <;> simp_all
    let c := linearHash G z
    have hc_wt : δ' * (l : ℝ) ≤ (rowWeight c : ℝ) := by
      have h1 := hG z hz_ne
      nlinarith
    have hfilt : (Finset.univ.filter fun p : OneRow =>
        (finXor fun i : Fin l => tupleRow p i && linearHash G x i) =
          (finXor fun i : Fin l => tupleRow p i && linearHash G y i)) =
        (Finset.univ.filter fun p : OneRow =>
          (finXor fun i : Fin l => tupleRow p i && c i) = false) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hlin : (finXor fun i : Fin l => tupleRow p i && c i) =
          xor (finXor fun i : Fin l => tupleRow p i && linearHash G x i)
            (finXor fun i : Fin l => tupleRow p i && linearHash G y i) := by
        apply boolZ2_injective
        rw [boolZ2_xor, boolZ2_finXor, boolZ2_finXor, boolZ2_finXor, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hci : c i = xor (linearHash G x i) (linearHash G y i) :=
          congrFun (linearHash_xor G x y) i
        rw [hci]
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        cases tupleRow p i <;> cases linearHash G x i <;> cases linearHash G y i <;>
          simp [boolZ2_false_eq, boolZ2_true_eq, h11]
      rw [hlin]
      cases finXor fun i : Fin l => tupleRow p i && linearHash G x i <;>
        cases finXor fun i : Fin l => tupleRow p i && linearHash G y i <;> simp
    rw [hfilt]
    have hbias := card_tupleRow_orth (w := w) c
    have hle_base : (l : ℝ) - 2 * (rowWeight c : ℝ) ≤ α * (l : ℝ) := by
      dsimp only [α]; linarith
    have hpow_le : ((l : ℝ) - 2 * (rowWeight c : ℝ)) ^ w ≤ (α * (l : ℝ)) ^ w :=
      hw_odd.strictMono_pow.monotone hle_base
    rw [mul_pow] at hpow_le
    have hpow_r : α ^ w * (l : ℝ) ^ w ≤ (1 / (r : ℝ)) * (l : ℝ) ^ w :=
      mul_le_mul_of_nonneg_right hαw_le (by positivity)
    rw [hOneRow_card]
    linarith
  -- Single-matrix collision count for `x ∉ X`: `≤ (1/2) * |OneMat|`.
  have hMatBad : ∀ x : Fin n → Bool, x ∉ X →
      ((Finset.univ.filter fun M : OneMat =>
        ∃ y ∈ X, linearHash (fun i => tupleRow (M i)) (linearHash G x) =
          linearHash (fun i => tupleRow (M i)) (linearHash G y)).card : ℝ) ≤
      (1 / 2) * (Fintype.card OneMat : ℝ) := by
    intro x hx
    let Sx := Finset.univ.filter fun M : OneMat =>
      ∃ y ∈ X, linearHash (fun i => tupleRow (M i)) (linearHash G x) =
        linearHash (fun i => tupleRow (M i)) (linearHash G y)
    have hsub : Sx ⊆ X.biUnion fun y =>
        Finset.univ.filter fun M : OneMat =>
          linearHash (fun i => tupleRow (M i)) (linearHash G x) =
            linearHash (fun i => tupleRow (M i)) (linearHash G y) := by
      intro M hM
      rcases (Finset.mem_filter.mp hM).2 with ⟨y, hy, heq⟩
      exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
    have hpi : ∀ y : Fin n → Bool,
        (Finset.univ.filter fun M : OneMat =>
          linearHash (fun i => tupleRow (M i)) (linearHash G x) =
            linearHash (fun i => tupleRow (M i)) (linearHash G y)).card =
        (Finset.univ.filter fun p : OneRow =>
          (finXor fun i : Fin l => tupleRow p i && linearHash G x i) =
            (finXor fun i : Fin l => tupleRow p i && linearHash G y i)).card ^ r := by
      intro y
      let Sy := Finset.univ.filter fun p : OneRow =>
        (finXor fun i : Fin l => tupleRow p i && linearHash G x i) =
          (finXor fun i : Fin l => tupleRow p i && linearHash G y i)
      have heq : (Finset.univ.filter fun M : OneMat =>
            linearHash (fun i => tupleRow (M i)) (linearHash G x) =
              linearHash (fun i => tupleRow (M i)) (linearHash G y)) =
          Fintype.piFinset fun _ : Fin r => Sy := by
        ext M
        rw [Finset.mem_filter, Fintype.mem_piFinset]
        simp only [Finset.mem_univ, true_and, Sy, Finset.mem_filter]
        constructor
        · intro h i; have hi := congrFun h i
          simpa only [linearHash_apply] using hi
        · intro h; funext i; simpa only [linearHash_apply] using h i
      rw [heq, Fintype.card_piFinset_const]
    have hexp_bound : ((1 + 1 / (r : ℝ)) / 2) ^ r ≤ 4 / (2 : ℝ) ^ r := by
      rw [div_pow]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h1 : (1 + 1 / (r : ℝ)) ^ r ≤ (Real.exp (1 / (r : ℝ))) ^ r :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (r : ℝ))]) r
      rw [← Real.exp_nat_mul] at h1
      have hmul : (r : ℝ) * (1 / (r : ℝ)) = 1 := by field_simp
      rw [hmul] at h1
      linarith [Real.exp_one_lt_d9]
    have h2r_ge : 8 * (X.card : ℝ) ≤ (2 : ℝ) ^ r := by
      have h1 : X.card ≤ 2 ^ Nat.clog 2 X.card := Nat.le_pow_clog (by omega) X.card
      have h2 : 8 * X.card ≤ 2 ^ r := by dsimp only [r]; rw [pow_add]; norm_num; omega
      exact_mod_cast h2
    have hcard_le : (Sx.card : ℝ) ≤ ∑ y ∈ X, (((1 + 1 / (r : ℝ)) / 2) ^ r *
        (Fintype.card OneMat : ℝ)) := by
      have hnat : Sx.card ≤ ∑ y ∈ X, (Finset.univ.filter fun M : OneMat =>
          linearHash (fun i => tupleRow (M i)) (linearHash G x) =
            linearHash (fun i => tupleRow (M i)) (linearHash G y)).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have hR : (Sx.card : ℝ) ≤ ∑ y ∈ X, ((Finset.univ.filter fun M : OneMat =>
          linearHash (fun i => tupleRow (M i)) (linearHash G x) =
            linearHash (fun i => tupleRow (M i)) (linearHash G y)).card : ℝ) := by
        exact_mod_cast hnat
      refine hR.trans (Finset.sum_le_sum fun y hy => ?_)
      rw [hpi y, Nat.cast_pow, hOneMat_card, ← hOneRow_card, ← mul_pow]
      have hne : x ≠ y := fun h => hx (h ▸ hy)
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hRowCol hne) r
    calc (Sx.card : ℝ)
        ≤ (X.card : ℝ) * (((1 + 1 / (r : ℝ)) / 2) ^ r * (Fintype.card OneMat : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul] at hcard_le; exact hcard_le
      _ ≤ (X.card : ℝ) * ((4 / (2 : ℝ) ^ r) * (Fintype.card OneMat : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hexp_bound (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      _ = ((4 * (X.card : ℝ)) / (2 : ℝ) ^ r) * (Fintype.card OneMat : ℝ) := by ring
      _ ≤ (1 / 2) * (Fintype.card OneMat : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          rw [div_le_iff₀ (by positivity)]
          linarith
  -- Union bound over `x ∉ X` across `κ = n + 1` independent copies of `OneMat`.
  let Bad := Finset.univ.filter fun P : Fin κ → OneMat =>
    ∃ x : Fin n → Bool, x ∉ X ∧ ∀ j : Fin κ, ∃ y ∈ X,
      linearHash (fun i => tupleRow (P j i)) (linearHash G x) =
        linearHash (fun i => tupleRow (P j i)) (linearHash G y)
  have hBad_lt : Bad.card < Fintype.card (Fin κ → OneMat) := by
    let Xc := (Finset.univ : Finset (Fin n → Bool)).filter fun x => x ∉ X
    have hsub : Bad ⊆ Xc.biUnion fun x =>
        Finset.univ.filter fun P : Fin κ → OneMat =>
          ∀ j : Fin κ, ∃ y ∈ X,
            linearHash (fun i => tupleRow (P j i)) (linearHash G x) =
              linearHash (fun i => tupleRow (P j i)) (linearHash G y) := by
      intro P hP
      rcases (Finset.mem_filter.mp hP).2 with ⟨x, hx, hall⟩
      exact Finset.mem_biUnion.mpr
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩⟩
    have hpi : ∀ x : Fin n → Bool,
        (Finset.univ.filter fun P : Fin κ → OneMat =>
          ∀ j : Fin κ, ∃ y ∈ X,
            linearHash (fun i => tupleRow (P j i)) (linearHash G x) =
              linearHash (fun i => tupleRow (P j i)) (linearHash G y)).card =
        (Finset.univ.filter fun M : OneMat =>
          ∃ y ∈ X, linearHash (fun i => tupleRow (M i)) (linearHash G x) =
            linearHash (fun i => tupleRow (M i)) (linearHash G y)).card ^ κ := by
      intro x
      let Sx := Finset.univ.filter fun M : OneMat =>
        ∃ y ∈ X, linearHash (fun i => tupleRow (M i)) (linearHash G x) =
          linearHash (fun i => tupleRow (M i)) (linearHash G y)
      have heq : (Finset.univ.filter fun P : Fin κ → OneMat =>
            ∀ j : Fin κ, ∃ y ∈ X,
              linearHash (fun i => tupleRow (P j i)) (linearHash G x) =
                linearHash (fun i => tupleRow (P j i)) (linearHash G y)) =
          Fintype.piFinset fun _ : Fin κ => Sx := by
        ext P
        rw [Finset.mem_filter, Fintype.mem_piFinset]
        simp only [Finset.mem_univ, true_and, Sx, Finset.mem_filter]
      rw [heq, Fintype.card_piFinset_const]
    have hR : (Bad.card : ℝ) ≤
        (Xc.card : ℝ) * ((1 / 2 : ℝ) ^ κ * (Fintype.card (Fin κ → OneMat) : ℝ)) := by
      have hnat : Bad.card ≤ ∑ x ∈ Xc, (Finset.univ.filter fun P : Fin κ → OneMat =>
          ∀ j : Fin κ, ∃ y ∈ X,
            linearHash (fun i => tupleRow (P j i)) (linearHash G x) =
              linearHash (fun i => tupleRow (P j i)) (linearHash G y)).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have h1 : (Bad.card : ℝ) ≤ ∑ x ∈ Xc, ((Finset.univ.filter fun M : OneMat =>
          ∃ y ∈ X, linearHash (fun i => tupleRow (M i)) (linearHash G x) =
            linearHash (fun i => tupleRow (M i)) (linearHash G y)).card : ℝ) ^ κ := by
        have h1' : (Bad.card : ℝ) ≤ ∑ x ∈ Xc, ((Finset.univ.filter fun P : Fin κ → OneMat =>
            ∀ j : Fin κ, ∃ y ∈ X,
              linearHash (fun i => tupleRow (P j i)) (linearHash G x) =
                linearHash (fun i => tupleRow (P j i)) (linearHash G y)).card : ℝ) := by
          exact_mod_cast hnat
        refine h1'.trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
        rw [hpi x, Nat.cast_pow]
      calc (Bad.card : ℝ)
          ≤ ∑ _x ∈ Xc, ((1 / 2 : ℝ) * (Fintype.card OneMat : ℝ)) ^ κ :=
            h1.trans (Finset.sum_le_sum fun x hx =>
              pow_le_pow_left₀ (Nat.cast_nonneg _) (hMatBad x (Finset.mem_filter.mp hx).2) κ)
        _ = (Xc.card : ℝ) * ((1 / 2 : ℝ) ^ κ * (Fintype.card (Fin κ → OneMat) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_pow]
            congr 2
            conv_rhs => rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    have hXc_le : (Xc.card : ℝ) ≤ (2 : ℝ) ^ n := by
      have h1 : Xc.card ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_filter_le _ _
      have h2 : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by simp
      exact_mod_cast h1.trans (le_of_eq h2)
    have htot : (Bad.card : ℝ) ≤ (1 / 2) * (Fintype.card (Fin κ → OneMat) : ℝ) := by
      calc (Bad.card : ℝ)
          ≤ (2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ κ * (Fintype.card (Fin κ → OneMat) : ℝ)) :=
            hR.trans (mul_le_mul_of_nonneg_right hXc_le
              (mul_nonneg (by positivity) (Nat.cast_nonneg _)))
        _ = ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ (n + 1)) * (Fintype.card (Fin κ → OneMat) : ℝ) := by
            dsimp only [κ]; ring
        _ = (1 / 2) * (Fintype.card (Fin κ → OneMat) : ℝ) := by
            rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
    have hcard_pos : (0 : ℝ) < (Fintype.card (Fin κ → OneMat) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    exact_mod_cast (by linarith : (Bad.card : ℝ) < (Fintype.card (Fin κ → OneMat) : ℝ))
  obtain ⟨P, _, hPnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (by simpa [Finset.card_univ] using hBad_lt :
      Bad.card < (Finset.univ : Finset (Fin κ → OneMat)).card)
  refine ⟨fun j i => tupleRow (P j i), fun j i => ?_, fun x => ⟨fun hall => ?_, fun hx j =>
    ⟨x, hx, rfl⟩⟩⟩
  · have h1 : (rowWeight (tupleRow (P j i)) : ℝ) ≤ (w : ℝ) := by
      exact_mod_cast rowWeight_tupleRow_le (P j i)
    exact h1.trans hw_ub
  · by_contra hnot
    exact hPnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hnot, hall⟩)

end Papers.arxiv_2607_28402
