module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guanmin Guo and Ruihu Li, "Construction of EAQECCs with imperfect ebits", arXiv:2605.23119 (v1,
2026-05-22), https://arxiv.org/abs/2605.23119. Original paper copyright (c) 2026 Guanmin Guo and
Ruihu Li, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2605_23119.ConcreteBobCodes

/-!
# Proposition 4.2(2): Seven Explicit Binary EAQECC-Ne Constructions (`arXiv:2605.23119v1`)

Unconditional formalization of all seven explicit binary codes in Proposition 4.2(2) of Guanmin
Guo and Ruihu Li, *Construction of EAQECCs with imperfect ebits* (`arXiv:2605.23119v1`), verified
under standard Lean axioms: `proposition_4_2_part2_case1`–`7` and
`exists_concrete_7_2_5_5_plus_11_5_3_binary`.
-/

public section

namespace Papers.arxiv_2605_23119

/-! ### Proposition 4.2(2): Seven Explicit Binary Codes -/

section Part2

private lemma combine_gf4_binary {I : Type*} [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod 2) (ZMod 2)} (hαβ : FiniteField.IsTraceDualBasis 2 α β)
    {n m k l c d codeK finK : ℕ}
    (hdim : 2 * n - 2 * k = l + 2 * c) (hk : n - c - l = codeK) (hfin : 2 ^ codeK = finK)
    (cols : Fin n → Fin k → ℕ)
    (hli : ∀ g : Fin (2 * k) → ZMod 2,
      (∀ j, ∑ i, g i * binaryDualXOfGF4 cols i j = 0) →
      (∀ j, ∑ i, g i * binaryDualZOfGF4 cols i j = 0) → ∀ i, g i = 0)
    (radCoeffs : Fin l → Fin (2 * k) → ZMod 2)
    (hrad_li : ∀ a : Fin l → ZMod 2,
      (∀ i, ∑ k', a k' * radCoeffs k' i = 0) → ∀ k', a k' = 0)
    (hrad_orth : ∀ (k' : Fin l) (i₁ : Fin (2 * k)), ∑ i₂, radCoeffs k' i₂ *
      ∑ j : Fin n, (binaryDualXOfGF4 cols i₁ j * binaryDualZOfGF4 cols i₂ j -
        binaryDualZOfGF4 cols i₁ j * binaryDualXOfGF4 cols i₂ j) = 0)
    (compIdx : Fin (2 * k - l) → Fin (2 * k))
    (hcomp_nondeg : ∀ g : Fin (2 * k - l) → ZMod 2, (∀ u₁, ∑ u₂, g u₂ * ∑ j : Fin n,
      (binaryDualXOfGF4 cols (compIdx u₁) j * binaryDualZOfGF4 cols (compIdx u₂) j -
        binaryDualZOfGF4 cols (compIdx u₁) j * binaryDualXOfGF4 cols (compIdx u₂) j) = 0) →
      ∀ u, g u = 0)
    (hdist : ∀ g : Fin (2 * k) → ZMod 2, (∃ i₁, ∑ i₂, g i₂ * ∑ j : Fin n,
      (binaryDualXOfGF4 cols i₁ j * binaryDualZOfGF4 cols i₂ j -
        binaryDualZOfGF4 cols i₁ j * binaryDualXOfGF4 cols i₂ j) ≠ 0) →
      d ≤ (Finset.univ.filter fun j : Fin n ↦ (∑ i, g i • binaryDualXOfGF4 cols i j) ≠ 0 ∨
        (∑ i, g i • binaryDualZOfGF4 cols i j) ≠ 0).card)
    (wit : Fin (2 * k) → ZMod 2)
    (hwit_nonrad : ∃ i₁, ∑ i₂, wit i₂ * ∑ j : Fin n, (binaryDualXOfGF4 cols i₁ j *
      binaryDualZOfGF4 cols i₂ j - binaryDualZOfGF4 cols i₁ j * binaryDualXOfGF4 cols i₂ j) ≠ 0)
    (hwit_wt : (Finset.univ.filter fun j : Fin n ↦
      (∑ i, wit i • binaryDualXOfGF4 cols i j) ≠ 0 ∨
      (∑ i, wit i • binaryDualZOfGF4 cols i j) ≠ 0).card = d)
    (hbob : ∃ (𝒮b : Subgroup (Matrix.quditPauliGroup α β (Fin m)))
      (Sb : Submodule (ZMod 2) (SymplecticSpace (ZMod 2) (Fin m))),
      pauliTau hαβ '' (𝒮b : Set _) = (Sb : Set (SymplecticSpace (ZMod 2) (Fin m))) ∧
      (∀ U ∈ 𝒮b, ∀ V ∈ 𝒮b, Commute U V) ∧ Disjoint 𝒮b (Subgroup.center _) ∧
      IsSymplecticIsotropic Sb ∧ Module.finrank (ZMod 2) Sb + c = Fintype.card (Fin m) ∧
      stabilizerDistance hαβ 𝒮b = 3) :
    ∃ Q : EAQECCNe hαβ (Fin n) (Fin m),
      IsFaithfulMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      IsProperlyMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      Q.numEbits = c ∧ Q.bobLogicalDim = c ∧ Q.codeDim = codeK ∧
      Module.finrank ℂ (stabilizerCodeSpace Q.jointStabilizer) = finK ∧
      eaStabilizerDistance hαβ Q.aliceStabilizer = d ∧
      stabilizerDistance hαβ Q.bobStabilizer = 3 := by
  obtain ⟨S, hrad, hdimS, hdistS, hwitS⟩ := exists_binary_ea_subspace_of_dualRows hdim
    (binaryDualXOfGF4 cols) (binaryDualZOfGF4 cols) hli radCoeffs hrad_li hrad_orth compIdx
    hcomp_nondeg hdist wit hwit_nonrad hwit_wt
  obtain ⟨Q, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    combine_symplecticSubspace_with_bob hαβ S hrad hdimS hdistS hwitS hbob
  exact ⟨Q, h1, h2, h3, h4, by rwa [Fintype.card_fin, hk] at h5,
    by rwa [Fintype.card_fin, hk, Nat.card_zmod, hfin] at h6, h7, h8⟩

private def cols7Part2 : Fin 7 → Fin 2 → ℕ
  | 0 => ![1, 0] | 1 => ![0, 1] | 2 => ![1, 1] | 3 => ![1, 2]
  | 4 => ![1, 3] | 5 => ![1, 1] | _ => ![1, 2]
private def cols8Part2 : Fin 8 → Fin 3 → ℕ
  | 0 => ![1, 0, 0] | 1 => ![0, 1, 0] | 2 => ![0, 0, 1] | 3 => ![3, 2, 3]
  | 4 => ![0, 3, 2] | 5 => ![2, 1, 1] | 6 => ![2, 2, 1] | _ => ![1, 0, 2]
private def cols9aPart2 : Fin 9 → Fin 4 → ℕ
  | 0 => ![1, 0, 0, 0] | 1 => ![0, 1, 0, 0] | 2 => ![0, 0, 1, 0] | 3 => ![0, 0, 0, 1]
  | 4 => ![0, 2, 2, 3] | 5 => ![1, 0, 3, 3] | 6 => ![1, 2, 0, 2] | 7 => ![2, 3, 0, 2]
  | _ => ![3, 2, 2, 1]
private def cols10Part2 : Fin 10 → Fin 4 → ℕ
  | 0 => ![3, 2, 1, 1] | 1 => ![0, 0, 3, 2] | 2 => ![0, 2, 3, 1] | 3 => ![1, 1, 1, 2]
  | 4 => ![1, 3, 1, 0] | 5 => ![0, 0, 2, 3] | 6 => ![1, 3, 3, 0] | 7 => ![1, 1, 0, 2]
  | 8 => ![3, 2, 3, 1] | _ => ![0, 3, 3, 2]
private def cols9bPart2 : Fin 9 → Fin 3 → ℕ
  | 0 => ![1, 0, 0] | 1 => ![0, 1, 0] | 2 => ![0, 0, 1] | 3 => ![0, 2, 1] | 4 => ![2, 1, 1]
  | 5 => ![1, 0, 2] | 6 => ![2, 3, 1] | 7 => ![3, 2, 3] | _ => ![1, 1, 0]
private def cols13Part2 : Fin 13 → Fin 3 → ℕ
  | 0 => ![1, 0, 0] | 1 => ![0, 1, 0] | 2 => ![0, 0, 1] | 3 => ![2, 3, 2] | 4 => ![2, 3, 1]
  | 5 => ![1, 2, 0] | 6 => ![1, 1, 0] | 7 => ![1, 0, 3] | 8 => ![3, 0, 3] | 9 => ![2, 1, 3]
  | 10 => ![1, 1, 1] | 11 => ![0, 3, 2] | _ => ![2, 1, 1]
private def cols12Part2 : Fin 12 → Fin 4 → ℕ
  | 0 => ![1, 0, 0, 0] | 1 => ![0, 1, 0, 0] | 2 => ![0, 0, 1, 0] | 3 => ![0, 0, 0, 1]
  | 4 => ![1, 2, 2, 2] | 5 => ![0, 3, 3, 1] | 6 => ![3, 0, 2, 2] | 7 => ![1, 3, 3, 2]
  | 8 => ![2, 1, 0, 1] | 9 => ![0, 1, 3, 1] | 10 => ![2, 1, 2, 0] | _ => ![3, 0, 1, 2]

private def maskOfFun : (k : ℕ) → (Fin k → ZMod 2) → ℕ
  | 0, _ => 0
  | k + 1, v => 2 * maskOfFun k (fun j ↦ v j.succ) + if v 0 = 0 then 0 else 1

private lemma maskOfFun_zero : ∀ (k : ℕ), maskOfFun k 0 = 0
  | 0 => rfl
  | k + 1 => by
    change 2 * maskOfFun k 0 + (if (0 : ZMod 2) = 0 then 0 else 1) = 0
    simp [maskOfFun_zero k]

private lemma maskOfFun_testBit :
    ∀ (k : ℕ) (v : Fin k → ZMod 2) (i : Fin k), (maskOfFun k v).testBit i.1 = decide (v i ≠ 0)
  | 0, _, i => Fin.elim0 i
  | k + 1, v, i => by
    cases i using Fin.cases with
    | zero =>
      have hmod : (2 * maskOfFun k (fun l ↦ v l.succ) + if v 0 = 0 then 0 else 1) % 2 =
          if v 0 = 0 then 0 else 1 := by split_ifs <;> omega
      simp only [maskOfFun, Fin.val_zero, Nat.testBit_zero, hmod]
      split_ifs with h <;> simp [h]
    | succ j =>
      have hdiv : (2 * maskOfFun k (fun l ↦ v l.succ) + if v 0 = 0 then 0 else 1) / 2 =
          maskOfFun k (fun l ↦ v l.succ) := by split_ifs <;> omega
      simpa [maskOfFun, Nat.testBit_succ, hdiv] using
        maskOfFun_testBit k (fun l ↦ v l.succ) j

private lemma maskOfFun_ne_zero_of_ne {r : ℕ} {g : Fin r → ZMod 2} {i : Fin r} (hi : g i ≠ 0) :
    maskOfFun r g ≠ 0 := fun h0 ↦ by
  have ht := maskOfFun_testBit r g i; rw [h0, Nat.zero_testBit] at ht; simp [hi] at ht

private lemma xor_two_mul_add (a b p q : ℕ) (hp : p < 2) (hq : q < 2) :
    (2 * a + p) ^^^ (2 * b + q) = 2 * (a ^^^ b) + (p ^^^ q) := by
  apply Nat.eq_of_testBit_eq
  intro k
  cases k with
  | zero =>
    have h1 : (2 * a + p) % 2 = p := by omega
    have h2 : (2 * b + q) % 2 = q := by omega
    have hpq : p ^^^ q < 2 := by
      rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;>
      rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;> decide
    have h3 : (2 * (a ^^^ b) + (p ^^^ q)) % 2 = p ^^^ q := by omega
    rw [Nat.testBit_xor]
    simp only [Nat.testBit_zero, h1, h2, h3]
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;>
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;> decide
  | succ k =>
    have h1 : (2 * a + p) / 2 = a := by omega
    have h2 : (2 * b + q) / 2 = b := by omega
    have hpq : p ^^^ q < 2 := by
      rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;>
      rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;> decide
    have h3 : (2 * (a ^^^ b) + (p ^^^ q)) / 2 = a ^^^ b := by omega
    rw [Nat.testBit_xor]
    simp only [Nat.testBit_succ, h1, h2, h3, Nat.testBit_xor]

private lemma maskOfFun_add :
    ∀ (k : ℕ) (u v : Fin k → ZMod 2),
      maskOfFun k (u + v) = maskOfFun k u ^^^ maskOfFun k v
  | 0, _, _ => by simp [maskOfFun]
  | k + 1, u, v => by
    have ih := maskOfFun_add k (fun j ↦ u j.succ) (fun j ↦ v j.succ)
    have hbit : ∀ x y : ZMod 2,
        (if x + y = 0 then 0 else 1) =
          (if x = 0 then 0 else 1) ^^^ (if y = 0 then 0 else 1) := by decide
    have hp : (if u 0 = 0 then 0 else 1) < 2 := by split_ifs <;> omega
    have hq : (if v 0 = 0 then 0 else 1) < 2 := by split_ifs <;> omega
    change 2 * maskOfFun k (fun j ↦ u j.succ + v j.succ) +
        (if u 0 + v 0 = 0 then 0 else 1) =
      (2 * maskOfFun k (fun j ↦ u j.succ) + (if u 0 = 0 then 0 else 1)) ^^^
        (2 * maskOfFun k (fun j ↦ v j.succ) + (if v 0 = 0 then 0 else 1))
    rw [show (fun j : Fin k ↦ u j.succ + v j.succ) =
      (fun j ↦ u j.succ) + (fun j ↦ v j.succ) from rfl, ih, hbit (u 0) (v 0)]
    exact (xor_two_mul_add _ _ _ _ hp hq).symm

private def popCountPair : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, x, z =>
    (if x % 2 == 1 || z % 2 == 1 then 1 else 0) + popCountPair k (x / 2) (z / 2)

private lemma popCountPair_maskOfFun :
    ∀ (k : ℕ) (u v : Fin k → ZMod 2),
      popCountPair k (maskOfFun k u) (maskOfFun k v) =
        (Finset.univ.filter fun j : Fin k ↦ u j ≠ 0 ∨ v j ≠ 0).card
  | 0, _, _ => by simp [popCountPair]
  | k + 1, u, v => by
    let u' : Fin k → ZMod 2 := fun j ↦ u j.succ
    let v' : Fin k → ZMod 2 := fun j ↦ v j.succ
    have hux : maskOfFun (k + 1) u = 2 * maskOfFun k u' + if u 0 = 0 then 0 else 1 := rfl
    have hvz : maskOfFun (k + 1) v = 2 * maskOfFun k v' + if v 0 = 0 then 0 else 1 := rfl
    have hmx_mod : (maskOfFun (k + 1) u % 2 == 1) = decide (u 0 ≠ 0) := by
      rw [hux]; by_cases h : u 0 = 0 <;> simp [h]
    have hmz_mod : (maskOfFun (k + 1) v % 2 == 1) = decide (v 0 ≠ 0) := by
      rw [hvz]; by_cases h : v 0 = 0 <;> simp [h]
    have hmx_div : maskOfFun (k + 1) u / 2 = maskOfFun k u' := by
      rw [hux]; split_ifs <;> omega
    have hmz_div : maskOfFun (k + 1) v / 2 = maskOfFun k v' := by
      rw [hvz]; split_ifs <;> omega
    rw [popCountPair, hmx_mod, hmz_mod, hmx_div, hmz_div, popCountPair_maskOfFun k u' v']
    simp only [Finset.card_filter, Fin.sum_univ_succ]
    congr 1
    by_cases hu : u 0 = 0 <;> by_cases hv : v 0 = 0 <;> simp [hu, hv]

private def sympMask {r n : ℕ} (dx dz : Fin r → Fin n → ZMod 2) (i₂ : Fin r) : ℕ :=
  maskOfFun r fun i₁ ↦ ∑ j : Fin n, (dx i₁ j * dz i₂ j - dz i₁ j * dx i₂ j)

private def checkLiGo : List ℕ → List ℕ → Bool → ℕ → ℕ → Bool
  | [], [], nz, accX, accZ => !nz || !(accX == 0 && accZ == 0)
  | x :: xs, z :: zs, nz, accX, accZ =>
    checkLiGo xs zs nz accX accZ && checkLiGo xs zs true (accX ^^^ x) (accZ ^^^ z)
  | _, _, _, _, _ => false

private lemma maskOfFun_cons_uncons {n a b : ℕ} {as bs : List ℕ}
    (hlen : (a :: as).length = (b :: bs).length)
    (M : Fin (b :: bs).length → Fin n → ZMod 2)
    (hM : ∀ i : Fin (b :: bs).length,
      maskOfFun n (M i) = (a :: as)[i.1]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)) :
    maskOfFun n (M 0) = a ∧
      ∀ i : Fin bs.length, maskOfFun n (M i.succ) =
        as[i.1]'(Nat.lt_of_lt_of_eq i.isLt (Nat.succ.inj hlen).symm) :=
  ⟨by simpa using hM 0, fun i ↦ by simpa using hM i.succ⟩

private lemma checkLiGo_spec (n : ℕ) :
    ∀ (xs zs : List ℕ) (hz : zs.length = xs.length)
      (dx dz : Fin xs.length → Fin n → ZMod 2),
      (∀ i : Fin xs.length, maskOfFun n (dx i) = xs[i.1]) →
      (∀ i : Fin xs.length, maskOfFun n (dz i) = zs[i.1]'(Nat.lt_of_lt_of_eq i.isLt hz.symm)) →
      ∀ (nz : Bool) (fx fz : Fin n → ZMod 2),
      checkLiGo xs zs nz (maskOfFun n fx) (maskOfFun n fz) = true →
      ∀ g : Fin xs.length → ZMod 2, (nz = true ∨ ∃ i, g i ≠ 0) →
        (fx + fun j ↦ ∑ i : Fin xs.length, g i * dx i j) ≠ 0 ∨
        (fz + fun j ↦ ∑ i : Fin xs.length, g i * dz i j) ≠ 0
  | [], [], _, _, _, _, _, _, fx, fz, h, _, hgnz => by
    rcases hgnz with rfl | ⟨i, _⟩
    · by_contra hcon; push Not at hcon
      have hfx : fx = 0 := by ext j; simpa using congrFun hcon.1 j
      have hfz : fz = 0 := by ext j; simpa using congrFun hcon.2 j
      simp [checkLiGo, hfx, hfz, maskOfFun_zero] at h
    · exact Fin.elim0 i
  | x :: xs, z :: zs, hz, dx, dz, hxs, hzs, nz, fx, fz, h, g, hgnz => by
    have hz' : zs.length = xs.length := Nat.succ.inj hz
    obtain ⟨hx0, hxs'⟩ := maskOfFun_cons_uncons rfl dx hxs
    obtain ⟨hz0, hzs'⟩ := maskOfFun_cons_uncons hz dz hzs
    simp only [checkLiGo, Bool.and_eq_true] at h
    have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases h2 (g 0) with hg0 | hg0
    · have hgnz' : nz = true ∨ ∃ i : Fin xs.length, g i.succ ≠ 0 := by
        rcases hgnz with rfl | ⟨i, hi⟩
        · exact Or.inl rfl
        · cases i using Fin.cases with
          | zero => exact absurd hg0 hi
          | succ j => exact Or.inr ⟨j, hi⟩
      have hsumX : (fx + fun j ↦ ∑ i, g i * dx i j) =
          fx + fun j ↦ ∑ i : Fin xs.length, g i.succ * dx i.succ j := by
        ext j; simp [Fin.sum_univ_succ, hg0]
      have hsumZ : (fz + fun j ↦ ∑ i, g i * dz i j) =
          fz + fun j ↦ ∑ i : Fin xs.length, g i.succ * dz i.succ j := by
        ext j; simp [Fin.sum_univ_succ, hg0]
      rw [hsumX, hsumZ]
      exact checkLiGo_spec n xs zs hz' (fun i ↦ dx i.succ) (fun i ↦ dz i.succ) hxs' hzs' nz
        fx fz h.1 (fun i ↦ g i.succ) hgnz'
    · have h2' : checkLiGo xs zs true (maskOfFun n (fx + dx 0))
          (maskOfFun n (fz + dz 0)) = true := by
        simpa [maskOfFun_add, hx0, hz0] using h.2
      have hsumX : (fx + fun j ↦ ∑ i, g i * dx i j) =
          (fx + dx 0) + fun j ↦ ∑ i : Fin xs.length, g i.succ * dx i.succ j := by
        ext j; simp [Fin.sum_univ_succ, hg0, add_assoc]
      have hsumZ : (fz + fun j ↦ ∑ i, g i * dz i j) =
          (fz + dz 0) + fun j ↦ ∑ i : Fin xs.length, g i.succ * dz i.succ j := by
        ext j; simp [Fin.sum_univ_succ, hg0, add_assoc]
      rw [hsumX, hsumZ]
      exact checkLiGo_spec n xs zs hz' (fun i ↦ dx i.succ) (fun i ↦ dz i.succ) hxs' hzs' true
        (fx + dx 0) (fz + dz 0) h2' (fun i ↦ g i.succ) (Or.inl rfl)
  | [], _ :: _, hz, _, _, _, _, _, _, _, _, _, _ => by simp at hz
  | _ :: _, [], hz, _, _, _, _, _, _, _, _, _, _ => by simp at hz

private def checkDistGo (n d : ℕ) :
    List ℕ → List ℕ → List ℕ → ℕ → ℕ → ℕ → Bool
  | [], [], [], accX, accZ, accG => accG == 0 || Nat.ble d (popCountPair n accX accZ)
  | x :: xs, z :: zs, g :: gs, accX, accZ, accG =>
    checkDistGo n d xs zs gs accX accZ accG &&
      checkDistGo n d xs zs gs (accX ^^^ x) (accZ ^^^ z) (accG ^^^ g)
  | _, _, _, _, _, _ => false

private lemma checkDistGo_spec (n d r₀ : ℕ) :
    ∀ (xs zs gs : List ℕ) (hz : zs.length = xs.length) (hg : gs.length = xs.length)
      (dx dz : Fin xs.length → Fin n → ZMod 2) (sy : Fin xs.length → Fin r₀ → ZMod 2),
      (∀ i : Fin xs.length, maskOfFun n (dx i) = xs[i.1]) →
      (∀ i : Fin xs.length, maskOfFun n (dz i) = zs[i.1]'(Nat.lt_of_lt_of_eq i.isLt hz.symm)) →
      (∀ i : Fin xs.length, maskOfFun r₀ (sy i) = gs[i.1]'(Nat.lt_of_lt_of_eq i.isLt hg.symm)) →
      ∀ (fx fz : Fin n → ZMod 2) (fg : Fin r₀ → ZMod 2),
      checkDistGo n d xs zs gs (maskOfFun n fx) (maskOfFun n fz) (maskOfFun r₀ fg) = true →
      ∀ c : Fin xs.length → ZMod 2,
        (∃ i₁ : Fin r₀, fg i₁ + ∑ i₂ : Fin xs.length, c i₂ * sy i₂ i₁ ≠ 0) →
        d ≤ (Finset.univ.filter fun j : Fin n ↦
          (fx j + ∑ i : Fin xs.length, c i • dx i j) ≠ 0 ∨
          (fz j + ∑ i : Fin xs.length, c i • dz i j) ≠ 0).card
  | [], [], [], _, _, _, _, _, _, _, _, fx, fz, fg, h, _, hne => by
    have hfgm : maskOfFun r₀ fg ≠ 0 := by
      obtain ⟨i₁, hi₁⟩ := hne
      have hi₁' : fg i₁ ≠ 0 := by simpa using hi₁
      exact maskOfFun_ne_zero_of_ne hi₁'
    simp only [checkDistGo, beq_iff_eq, Bool.or_eq_true, hfgm, false_or] at h
    have hle := (popCountPair_maskOfFun n fx fz).symm ▸ Nat.le_of_ble_eq_true h
    simpa using hle
  | x :: xs, z :: zs, g :: gs, hz, hg, dx, dz, sy, hxs, hzs, hgs, fx, fz, fg, h, c, hne => by
    have hz' : zs.length = xs.length := Nat.succ.inj hz
    have hg' : gs.length = xs.length := Nat.succ.inj hg
    obtain ⟨hx0, hxs'⟩ := maskOfFun_cons_uncons rfl dx hxs
    obtain ⟨hz0, hzs'⟩ := maskOfFun_cons_uncons hz dz hzs
    obtain ⟨hg0, hgs'⟩ := maskOfFun_cons_uncons hg sy hgs
    simp only [checkDistGo, Bool.and_eq_true] at h
    have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases h2 (c 0) with hc0 | hc0
    · have hne' :
          ∃ i₁ : Fin r₀, fg i₁ + ∑ i₂ : Fin xs.length, c i₂.succ * sy i₂.succ i₁ ≠ 0 := by
        simpa [Fin.sum_univ_succ, hc0] using hne
      simpa [Fin.sum_univ_succ, hc0] using
        checkDistGo_spec n d r₀ xs zs gs hz' hg' (fun i ↦ dx i.succ) (fun i ↦ dz i.succ)
          (fun i ↦ sy i.succ) hxs' hzs' hgs' fx fz fg h.1 (fun i ↦ c i.succ) hne'
    · have h2' : checkDistGo n d xs zs gs (maskOfFun n (fx + dx 0))
          (maskOfFun n (fz + dz 0)) (maskOfFun r₀ (fg + sy 0)) = true := by
        simpa [maskOfFun_add, hx0, hz0, hg0] using h.2
      have hne' : ∃ i₁ : Fin r₀,
          (fg + sy 0) i₁ + ∑ i₂ : Fin xs.length, c i₂.succ * sy i₂.succ i₁ ≠ 0 := by
        simpa [Fin.sum_univ_succ, hc0, add_assoc] using hne
      simpa [Fin.sum_univ_succ, hc0, add_assoc] using
        checkDistGo_spec n d r₀ xs zs gs hz' hg' (fun i ↦ dx i.succ) (fun i ↦ dz i.succ)
          (fun i ↦ sy i.succ) hxs' hzs' hgs' (fx + dx 0) (fz + dz 0) (fg + sy 0) h2'
          (fun i ↦ c i.succ) hne'
  | [], _ :: _, _, hz, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp at hz
  | _ :: _, [], _, hz, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp at hz
  | [], [], _ :: _, _, hg, _, _, _, _, _, _, _, _, _, _, _, _ => by simp at hg
  | _ :: _, _ :: _, [], _, hg, _, _, _, _, _, _, _, _, _, _, _, _ => by simp at hg

private lemma hli_of_masks {r n : ℕ} (dx dz : Fin r → Fin n → ZMod 2) (xm zm : List ℕ)
    (hx_len : xm.length = r) (hz_len : zm.length = r)
    (hxm : ∀ i : Fin r, maskOfFun n (dx i) = xm[i.1]'(hx_len ▸ i.isLt))
    (hzm : ∀ i : Fin r, maskOfFun n (dz i) = zm[i.1]'(hz_len ▸ i.isLt))
    (h : checkLiGo xm zm false 0 0 = true) :
    ∀ g : Fin r → ZMod 2, (∀ j : Fin n, ∑ i : Fin r, g i * dx i j = 0) →
      (∀ j : Fin n, ∑ i : Fin r, g i * dz i j = 0) → ∀ i : Fin r, g i = 0 := by
  subst hx_len
  intro g hX hZ i; by_contra hgi
  have hne := checkLiGo_spec n xm zm hz_len dx dz hxm hzm false 0 0
    (by simpa [maskOfFun_zero] using h) g (Or.inr ⟨i, hgi⟩)
  rcases hne with hneX | hneZ
  · exact hneX (by ext j; simpa using hX j)
  · exact hneZ (by ext j; simpa using hZ j)

private lemma hcomp_of_masks {r n : ℕ} (dx dz : Fin r → Fin n → ZMod 2) (gm : List ℕ)
    (hg_len : gm.length = r)
    (hgm : ∀ i : Fin r, sympMask dx dz i = gm[i.1]'(hg_len ▸ i.isLt))
    (h : checkLiGo gm gm false 0 0 = true) :
    ∀ g : Fin r → ZMod 2, (∀ u₁ : Fin r, ∑ u₂ : Fin r, g u₂ *
      ∑ j : Fin n, (dx u₁ j * dz u₂ j - dz u₁ j * dx u₂ j) = 0) → ∀ u : Fin r, g u = 0 :=
  fun g hg u ↦ hli_of_masks (fun i₂ i₁ ↦ ∑ j : Fin n, (dx i₁ j * dz i₂ j - dz i₁ j * dx i₂ j))
    (fun i₂ i₁ ↦ ∑ j : Fin n, (dx i₁ j * dz i₂ j - dz i₁ j * dx i₂ j))
    gm gm hg_len hg_len hgm hgm h g hg hg u

private lemma hdist_of_masks {r n d : ℕ} (dx dz : Fin r → Fin n → ZMod 2) (xm zm gm : List ℕ)
    (hx_len : xm.length = r) (hz_len : zm.length = r) (hg_len : gm.length = r)
    (hxm : ∀ i : Fin r, maskOfFun n (dx i) = xm[i.1]'(hx_len ▸ i.isLt))
    (hzm : ∀ i : Fin r, maskOfFun n (dz i) = zm[i.1]'(hz_len ▸ i.isLt))
    (hgm : ∀ i : Fin r, sympMask dx dz i = gm[i.1]'(hg_len ▸ i.isLt))
    (h : checkDistGo n d xm zm gm 0 0 0 = true) :
    ∀ g : Fin r → ZMod 2, (∃ i₁ : Fin r, ∑ i₂ : Fin r, g i₂ *
        ∑ j : Fin n, (dx i₁ j * dz i₂ j - dz i₁ j * dx i₂ j) ≠ 0) →
      d ≤ (Finset.univ.filter fun j : Fin n ↦
        (∑ i : Fin r, g i • dx i j) ≠ 0 ∨ (∑ i : Fin r, g i • dz i j) ≠ 0).card := by
  subst hx_len
  intro g ⟨i₁, hi₁⟩
  simpa using checkDistGo_spec n d xm.length xm zm gm hz_len hg_len dx dz
    (fun i₂ i₁ ↦ ∑ j : Fin n, (dx i₁ j * dz i₂ j - dz i₁ j * dx i₂ j))
    hxm hzm hgm 0 0 0 (by simpa [maskOfFun_zero] using h) g ⟨i₁, by simpa using hi₁⟩

private def innerBitParity : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, x, z => (x % 2 == 1 && z % 2 == 1) ^^ innerBitParity k (x / 2) (z / 2)

private lemma innerBitParity_maskOfFun :
    ∀ (k : ℕ) (u v : Fin k → ZMod 2),
      innerBitParity k (maskOfFun k u) (maskOfFun k v) =
        decide ((∑ j : Fin k, u j * v j) ≠ 0)
  | 0, _, _ => by simp [innerBitParity]
  | k + 1, u, v => by
    let u' : Fin k → ZMod 2 := fun j ↦ u j.succ
    let v' : Fin k → ZMod 2 := fun j ↦ v j.succ
    have hux : maskOfFun (k + 1) u = 2 * maskOfFun k u' + if u 0 = 0 then 0 else 1 := rfl
    have hvz : maskOfFun (k + 1) v = 2 * maskOfFun k v' + if v 0 = 0 then 0 else 1 := rfl
    have hmx_mod : (maskOfFun (k + 1) u % 2 == 1) = decide (u 0 ≠ 0) := by
      rw [hux]; by_cases h : u 0 = 0 <;> simp [h]
    have hmz_mod : (maskOfFun (k + 1) v % 2 == 1) = decide (v 0 ≠ 0) := by
      rw [hvz]; by_cases h : v 0 = 0 <;> simp [h]
    have hmx_div : maskOfFun (k + 1) u / 2 = maskOfFun k u' := by
      rw [hux]; split_ifs <;> omega
    have hmz_div : maskOfFun (k + 1) v / 2 = maskOfFun k v' := by
      rw [hvz]; split_ifs <;> omega
    have hmul : ∀ a b : ZMod 2,
        (decide (a ≠ 0) && decide (b ≠ 0)) = decide (a * b ≠ 0) := by decide
    have hadd : ∀ a b : ZMod 2,
        (decide (a ≠ 0) ^^ decide (b ≠ 0)) = decide (a + b ≠ 0) := by decide
    rw [innerBitParity, hmx_mod, hmz_mod, hmx_div, hmz_div,
      innerBitParity_maskOfFun k u' v', Fin.sum_univ_succ, hmul, hadd]

private def sympMaskList (n x₂ z₂ : ℕ) : List ℕ → List ℕ → ℕ
  | [], [] => 0
  | x₁ :: xs, z₁ :: zs =>
    2 * sympMaskList n x₂ z₂ xs zs +
      if innerBitParity n x₁ z₂ != innerBitParity n z₁ x₂ then 1 else 0
  | _, _ => 0

private lemma sympMaskList_eq (n : ℕ) :
    ∀ (xs zs : List ℕ) (hz : zs.length = xs.length)
      (dx dz : Fin xs.length → Fin n → ZMod 2),
      (∀ i : Fin xs.length, maskOfFun n (dx i) = xs[i.1]) →
      (∀ i : Fin xs.length, maskOfFun n (dz i) = zs[i.1]'(Nat.lt_of_lt_of_eq i.isLt hz.symm)) →
      ∀ (u v : Fin n → ZMod 2),
      sympMaskList n (maskOfFun n u) (maskOfFun n v) xs zs =
        maskOfFun xs.length fun i₁ ↦ ∑ j : Fin n, (dx i₁ j * v j - dz i₁ j * u j)
  | [], [], _, _, _, _, _, _, _ => rfl
  | x₁ :: xs, z₁ :: zs, hz, dx, dz, hxs, hzs, u, v => by
    have hz' : zs.length = xs.length := Nat.succ.inj hz
    obtain ⟨hx0, hxs'⟩ := maskOfFun_cons_uncons rfl dx hxs
    obtain ⟨hz0, hzs'⟩ := maskOfFun_cons_uncons hz dz hzs
    have ih := sympMaskList_eq n xs zs hz' (fun i ↦ dx i.succ) (fun i ↦ dz i.succ) hxs' hzs' u v
    have hsub : ∀ a b : ZMod 2,
        (if (decide (a ≠ 0) != decide (b ≠ 0)) then (1 : ℕ) else 0) =
          if a - b = 0 then 0 else 1 := by decide
    have hbit0 : (if innerBitParity n x₁ (maskOfFun n v) != innerBitParity n z₁ (maskOfFun n u)
        then 1 else 0) =
        if (∑ j : Fin n, (dx 0 j * v j - dz 0 j * u j)) = 0 then 0 else 1 := by
      rw [← hx0, ← hz0, innerBitParity_maskOfFun, innerBitParity_maskOfFun,
        Finset.sum_sub_distrib, hsub]
    change 2 * sympMaskList n (maskOfFun n u) (maskOfFun n v) xs zs + _ =
      2 * maskOfFun xs.length (fun i₁ ↦ ∑ j : Fin n, (dx i₁.succ j * v j - dz i₁.succ j * u j)) +
        _
    rw [ih, hbit0]
  | [], _ :: _, hz, _, _, _, _, _, _ => by simp at hz
  | _ :: _, [], hz, _, _, _, _, _, _ => by simp at hz

private def checkSympAt (n : ℕ) (xm zm : List ℕ) : List ℕ → List ℕ → List ℕ → Bool
  | [], [], [] => true
  | x :: xs, z :: zs, g :: gs =>
    (sympMaskList n x z xm zm == g) && checkSympAt n xm zm xs zs gs
  | _, _, _ => false

private lemma checkSympAt_spec (n : ℕ) (xm zm : List ℕ)
    (hz : zm.length = xm.length)
    (dx dz : Fin xm.length → Fin n → ZMod 2)
    (hxs : ∀ i : Fin xm.length, maskOfFun n (dx i) = xm[i.1])
    (hzs : ∀ i : Fin xm.length,
      maskOfFun n (dz i) = zm[i.1]'(Nat.lt_of_lt_of_eq i.isLt hz.symm)) :
    ∀ (xs zs gs : List ℕ) (hzs' : zs.length = xs.length) (hgs' : gs.length = xs.length)
      (fx fz : Fin xs.length → Fin n → ZMod 2),
      (∀ i : Fin xs.length, maskOfFun n (fx i) = xs[i.1]) →
      (∀ i : Fin xs.length,
        maskOfFun n (fz i) = zs[i.1]'(Nat.lt_of_lt_of_eq i.isLt hzs'.symm)) →
      checkSympAt n xm zm xs zs gs = true →
      ∀ i : Fin xs.length,
        maskOfFun xm.length (fun i₁ ↦ ∑ j : Fin n, (dx i₁ j * fz i j - dz i₁ j * fx i j)) =
          gs[i.1]'(Nat.lt_of_lt_of_eq i.isLt hgs'.symm)
  | [], [], [], _, _, _, _, _, _, _, i => Fin.elim0 i
  | x :: xs, z :: zs, g :: gs, hzs', hgs', fx, fz, hfx, hfz, h, i => by
    simp only [checkSympAt, Bool.and_eq_true, beq_iff_eq] at h
    cases i using Fin.cases with
    | zero =>
      have hx0 : maskOfFun n (fx 0) = x := by simpa using hfx 0
      have hz0 : maskOfFun n (fz 0) = z := by simpa using hfz 0
      have heq := sympMaskList_eq n xm zm hz dx dz hxs hzs (fx 0) (fz 0)
      rw [hx0, hz0, h.1] at heq
      simpa using heq.symm
    | succ j =>
      have hzs'' : zs.length = xs.length := Nat.succ.inj hzs'
      have hgs'' : gs.length = xs.length := Nat.succ.inj hgs'
      obtain ⟨_, hfx'⟩ := maskOfFun_cons_uncons rfl fx hfx
      obtain ⟨_, hfz'⟩ := maskOfFun_cons_uncons hzs' fz hfz
      simpa using checkSympAt_spec n xm zm hz dx dz hxs hzs xs zs gs hzs'' hgs''
        (fun u ↦ fx u.succ) (fun u ↦ fz u.succ) hfx' hfz' h.2 j
  | [], _ :: _, _, hzs', _, _, _, _, _, _, _ => by simp at hzs'
  | _ :: _, [], _, hzs', _, _, _, _, _, _, _ => by simp at hzs'
  | [], [], _ :: _, _, hgs', _, _, _, _, _, _ => by simp at hgs'
  | _ :: _, _ :: _, [], _, hgs', _, _, _, _, _, _ => by simp at hgs'

private lemma hgm_of_masks {r n : ℕ} (dx dz : Fin r → Fin n → ZMod 2) (xm zm gm : List ℕ)
    (hx_len : xm.length = r) (hz_len : zm.length = r) (hg_len : gm.length = r)
    (hxm : ∀ i : Fin r, maskOfFun n (dx i) = xm[i.1]'(Nat.lt_of_lt_of_eq i.isLt hx_len.symm))
    (hzm : ∀ i : Fin r, maskOfFun n (dz i) = zm[i.1]'(Nat.lt_of_lt_of_eq i.isLt hz_len.symm))
    (h : checkSympAt n xm zm xm zm gm = true) :
    ∀ i : Fin r, sympMask dx dz i = gm[i.1]'(Nat.lt_of_lt_of_eq i.isLt hg_len.symm) := by
  subst hx_len
  exact checkSympAt_spec n xm zm hz_len dx dz hxm hzm xm zm gm hz_len hg_len dx dz hxm hzm h

private lemma maskOfFun_finCast : ∀ {a b : ℕ} (h : a = b) (v : Fin b → ZMod 2),
    maskOfFun a (v ∘ Fin.cast h) = maskOfFun b v
  | _, _, rfl, _ => rfl

private def xorCombo : ℕ → List ℕ → ℕ
  | _, [] => 0
  | m, x :: xs => if m % 2 == 1 then x ^^^ xorCombo (m / 2) xs else xorCombo (m / 2) xs

private lemma xorCombo_maskOfFun (k : ℕ) :
    ∀ (xs : List ℕ) (M : Fin xs.length → Fin k → ZMod 2),
      (∀ i : Fin xs.length, maskOfFun k (M i) = xs[i.1]) →
      ∀ (g : Fin xs.length → ZMod 2),
      xorCombo (maskOfFun xs.length g) xs =
        maskOfFun k fun j ↦ ∑ i : Fin xs.length, g i * M i j
  | [], _, _, _ => by
    change 0 = maskOfFun k 0
    simp [maskOfFun_zero]
  | x :: xs, M, hM, g => by
    have hM0 : maskOfFun k (M 0) = x := by simpa using hM 0
    have hM' : ∀ i : Fin xs.length, maskOfFun k (M i.succ) = xs[i.1] :=
      fun i ↦ by simpa using hM i.succ
    have ih := xorCombo_maskOfFun k xs (fun i ↦ M i.succ) hM' (fun i ↦ g i.succ)
    have hdiv : maskOfFun (x :: xs).length g / 2 = maskOfFun xs.length (fun i ↦ g i.succ) := by
      change (2 * maskOfFun xs.length (fun i ↦ g i.succ) + if g 0 = 0 then 0 else 1) / 2 = _
      split_ifs <;> omega
    have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases h2 (g 0) with hg0 | hg0
    · have hmod : (maskOfFun (x :: xs).length g % 2 == 1) = false := by
        change ((2 * maskOfFun xs.length (fun i ↦ g i.succ) +
          if g 0 = 0 then 0 else 1) % 2 == 1) = false
        simp [hg0]
      have hsum : (fun j ↦ ∑ i, g i * M i j) =
          fun j ↦ ∑ i : Fin xs.length, g i.succ * M i.succ j := by
        ext j; simp [Fin.sum_univ_succ, hg0]
      rw [xorCombo, hmod, hdiv, ih, hsum]; simp
    · have hmod : (maskOfFun (x :: xs).length g % 2 == 1) = true := by
        change ((2 * maskOfFun xs.length (fun i ↦ g i.succ) +
          if g 0 = 0 then 0 else 1) % 2 == 1) = true
        simp [hg0]
      have hsum : (fun j ↦ ∑ i, g i * M i j) =
          M 0 + fun j ↦ ∑ i : Fin xs.length, g i.succ * M i.succ j := by
        ext j; simp [Fin.sum_univ_succ, hg0]
      rw [xorCombo, hmod, hdiv, ih, hsum, maskOfFun_add, hM0]; simp

private def subMaskList (m : ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: is => 2 * subMaskList m is + if m.testBit i then 1 else 0

private lemma subMaskList_eq {r : ℕ} (v : Fin r → ZMod 2) :
    ∀ (idxs : List ℕ) (f : Fin idxs.length → Fin r),
      (∀ u : Fin idxs.length, (f u).1 = idxs[u.1]) →
      subMaskList (maskOfFun r v) idxs = maskOfFun idxs.length (v ∘ f)
  | [], _, _ => rfl
  | i :: is, f, hf => by
    have hf0 : (f 0).1 = i := by simpa using hf 0
    have hf' : ∀ u : Fin is.length, (f u.succ).1 = is[u.1] := fun u ↦ by simpa using hf u.succ
    have ih := subMaskList_eq v is (fun u ↦ f u.succ) hf'
    have hbit : ((maskOfFun r v).testBit i) = decide (v (f 0) ≠ 0) := by
      rw [← hf0]; exact maskOfFun_testBit r v (f 0)
    change 2 * subMaskList (maskOfFun r v) is +
        (if (maskOfFun r v).testBit i then 1 else 0) =
      2 * maskOfFun is.length (fun u ↦ v (f u.succ)) + if v (f 0) = 0 then 0 else 1
    rw [ih, hbit]
    by_cases h : v (f 0) = 0 <;> simp [h] <;> rfl

private lemma hcomp_of_submasks {r n m : ℕ} (dx dz : Fin r → Fin n → ZMod 2) (gm : List ℕ)
    (hg_len : gm.length = r)
    (hgm : ∀ i : Fin r, sympMask dx dz i = gm[i.1]'(Nat.lt_of_lt_of_eq i.isLt hg_len.symm))
    (compIdx : Fin m → Fin r) (idxs : List ℕ) (hidx_len : idxs.length = m)
    (hidx : ∀ u : Fin m, (compIdx u).1 = idxs[u.1]'(Nat.lt_of_lt_of_eq u.isLt hidx_len.symm))
    (h : checkLiGo (idxs.map fun i₂ ↦ subMaskList (gm.getD i₂ 0) idxs)
      (idxs.map fun i₂ ↦ subMaskList (gm.getD i₂ 0) idxs) false 0 0 = true) :
    ∀ g : Fin m → ZMod 2, (∀ u₁ : Fin m, ∑ u₂ : Fin m, g u₂ *
      ∑ j : Fin n, (dx (compIdx u₁) j * dz (compIdx u₂) j -
        dz (compIdx u₁) j * dx (compIdx u₂) j) = 0) → ∀ u : Fin m, g u = 0 := by
  subst hidx_len
  let cgm := idxs.map fun i₂ ↦ subMaskList (gm.getD i₂ 0) idxs
  let M : Fin idxs.length → Fin idxs.length → ZMod 2 := fun u₂ u₁ ↦
    ∑ j : Fin n, (dx (compIdx u₁) j * dz (compIdx u₂) j -
      dz (compIdx u₁) j * dx (compIdx u₂) j)
  have hM : ∀ u₂ : Fin idxs.length, maskOfFun idxs.length (M u₂) = cgm[u₂.1]'(by simp [cgm]) := by
    intro u₂
    have hcgm : cgm[u₂.1]'(by simp [cgm]) = subMaskList (gm.getD idxs[u₂.1] 0) idxs := by
      simp [cgm]
    have hlt : (compIdx u₂).1 < gm.length := Nat.lt_of_lt_of_eq (compIdx u₂).isLt hg_len.symm
    have hg_eq : gm.getD (compIdx u₂).1 0 = gm[(compIdx u₂).1]'hlt := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    have hsub := subMaskList_eq (fun i₁ ↦ ∑ j : Fin n, (dx i₁ j * dz (compIdx u₂) j -
      dz i₁ j * dx (compIdx u₂) j)) idxs compIdx hidx
    rw [hcgm, ← hidx u₂, hg_eq, ← hgm (compIdx u₂)]
    exact hsub.symm
  exact fun g hg u ↦ hli_of_masks M M cgm cgm (by simp [cgm]) (by simp [cgm]) hM hM h g hg hg u

private lemma hrad_orth_of_masks {r n l : ℕ} (dx dz : Fin r → Fin n → ZMod 2)
    (gm : List ℕ) (hg_len : gm.length = r)
    (hgm : ∀ i : Fin r, sympMask dx dz i = gm[i.1]'(Nat.lt_of_lt_of_eq i.isLt hg_len.symm))
    (radCoeffs : Fin l → Fin r → ZMod 2) (rm : List ℕ) (hr_len : rm.length = l)
    (hrm : ∀ k' : Fin l,
      maskOfFun r (radCoeffs k') = rm[k'.1]'(Nat.lt_of_lt_of_eq k'.isLt hr_len.symm))
    (h : rm.all (fun m ↦ xorCombo m gm == 0) = true) :
    ∀ (k' : Fin l) (i₁ : Fin r), ∑ i₂ : Fin r, radCoeffs k' i₂ *
      ∑ j : Fin n, (dx i₁ j * dz i₂ j - dz i₁ j * dx i₂ j) = 0 := by
  subst hg_len
  intro k' i₁
  have hmem : rm[k'.1]'(Nat.lt_of_lt_of_eq k'.isLt hr_len.symm) ∈ rm := List.getElem_mem _
  have hzero : xorCombo rm[k'.1] gm = 0 := by simpa using List.all_eq_true.mp h _ hmem
  have hcombo := xorCombo_maskOfFun gm.length gm
    (fun i₂ i₁ ↦ ∑ j : Fin n, (dx i₁ j * dz i₂ j - dz i₁ j * dx i₂ j)) hgm (radCoeffs k')
  rw [hrm k', hzero] at hcombo
  have ht := maskOfFun_testBit gm.length
    (fun i₁ ↦ ∑ i₂ : Fin gm.length, radCoeffs k' i₂ *
      ∑ j : Fin n, (dx i₁ j * dz i₂ j - dz i₁ j * dx i₂ j)) i₁
  rw [← hcombo, Nat.zero_testBit] at ht
  simpa using ht.symm

private lemma hwit_nonrad_of_masks {r n : ℕ} (dx dz : Fin r → Fin n → ZMod 2)
    (gm : List ℕ) (hg_len : gm.length = r)
    (hgm : ∀ i : Fin r, sympMask dx dz i = gm[i.1]'(Nat.lt_of_lt_of_eq i.isLt hg_len.symm))
    (wit : Fin r → ZMod 2) (wm : ℕ) (hwm : maskOfFun r wit = wm)
    (h : (xorCombo wm gm != 0) = true) :
    ∃ i₁ : Fin r, ∑ i₂ : Fin r, wit i₂ *
      ∑ j : Fin n, (dx i₁ j * dz i₂ j - dz i₁ j * dx i₂ j) ≠ 0 := by
  subst hg_len
  by_contra h0; push Not at h0
  have hcombo := xorCombo_maskOfFun gm.length gm
    (fun i₂ i₁ ↦ ∑ j : Fin n, (dx i₁ j * dz i₂ j - dz i₁ j * dx i₂ j)) hgm wit
  have hfun : (fun i₁ : Fin gm.length ↦ ∑ i₂ : Fin gm.length, wit i₂ *
      ∑ j : Fin n, (dx i₁ j * dz i₂ j - dz i₁ j * dx i₂ j)) = 0 := funext h0
  rw [hwm, hfun, maskOfFun_zero] at hcombo
  simp [hcombo] at h

private lemma hwit_wt_of_masks {r n d : ℕ} (dx dz : Fin r → Fin n → ZMod 2)
    (xm zm : List ℕ) (hx_len : xm.length = r) (hz_len : zm.length = r)
    (hxm : ∀ i : Fin r, maskOfFun n (dx i) = xm[i.1]'(Nat.lt_of_lt_of_eq i.isLt hx_len.symm))
    (hzm : ∀ i : Fin r, maskOfFun n (dz i) = zm[i.1]'(Nat.lt_of_lt_of_eq i.isLt hz_len.symm))
    (wit : Fin r → ZMod 2) (wm : ℕ) (hwm : maskOfFun r wit = wm)
    (h : popCountPair n (xorCombo wm xm) (xorCombo wm zm) = d) :
    (Finset.univ.filter fun j : Fin n ↦
      (∑ i : Fin r, wit i • dx i j) ≠ 0 ∨ (∑ i : Fin r, wit i • dz i j) ≠ 0).card = d := by
  subst hx_len
  have hx := xorCombo_maskOfFun n xm dx hxm wit
  have hz := xorCombo_maskOfFun n zm (fun i ↦ dz (Fin.cast hz_len i))
    (fun i ↦ by simpa using hzm (Fin.cast hz_len i)) (wit ∘ Fin.cast hz_len)
  have hsum_z : (fun j : Fin n ↦ ∑ i : Fin zm.length, (wit ∘ Fin.cast hz_len) i *
      dz (Fin.cast hz_len i) j) = fun j : Fin n ↦ ∑ i : Fin xm.length, wit i * dz i j := by
    ext j; exact Fintype.sum_equiv (finCongr hz_len) _ _ fun _ ↦ rfl
  rw [maskOfFun_finCast hz_len wit, hwm, hsum_z] at hz
  rw [hwm] at hx
  rw [hx, hz, popCountPair_maskOfFun] at h
  simpa [smul_eq_mul] using h

private def xm7 : List ℕ := [125, 0, 54, 88]
private def zm7 : List ℕ := [0, 125, 88, 110]
private def gm7 : List ℕ := [4, 12, 3, 2]
private def xm8 : List ℕ := [137, 104, 50, 88, 108, 152]
private def zm8 : List ℕ := [104, 225, 88, 106, 152, 244]
private def gm8 : List ℕ := [26, 53, 26, 53, 15, 10]
private def xm9a : List ℕ := [353, 384, 130, 464, 36, 304, 312, 240]
private def zm9a : List ℕ := [384, 225, 464, 338, 304, 276, 240, 456]
private def gm9a : List ℕ := [198, 141, 75, 198, 0, 0, 13, 11]
private def xm10 : List ℕ := [473, 257, 728, 853, 863, 870, 293, 682]
private def zm10 : List ℕ := [257, 216, 853, 397, 870, 57, 682, 911]
private def gm10 : List ℕ := [0, 0, 0, 0, 160, 80, 32, 16]
private def xm9b : List ℕ := [417, 208, 338, 200, 220, 160]
private def zm9b : List ℕ := [208, 369, 200, 410, 160, 124]
private def gm9b : List ℕ := [20, 60, 51, 34, 7, 14]
private def xm13 : List ℕ := [1505, 4888, 7770, 2104, 6036, 2952]
private def zm13 : List ℕ := [4888, 5881, 2104, 5730, 2952, 7196]
private def gm13 : List ℕ := [12, 8, 41, 23, 40, 20]
private def xm12 : List ℕ := [2257, 3392, 1954, 176, 2724, 1776, 808, 2256]
private def zm12 : List ℕ := [3392, 1425, 176, 1810, 1776, 3156, 2256, 3064]
private def gm12 : List ℕ := [106, 213, 10, 5, 130, 65, 35, 18]

/-- **Proposition 4.2(2), Code 1**: constructive existence of a faithful properly matching
combination EAQECC-Ne `[[7, 2, 5; 5]]_2 + [[11, 5, 3]]_2`. -/
theorem proposition_4_2_part2_case1 {I : Type*} [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod 2) (ZMod 2)} (hαβ : FiniteField.IsTraceDualBasis 2 α β) :
    ∃ Q : EAQECCNe hαβ (Fin 7) (Fin 11),
      IsFaithfulMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      IsProperlyMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      Q.numEbits = 5 ∧ Q.bobLogicalDim = 5 ∧ Q.codeDim = 2 ∧
      Module.finrank ℂ (stabilizerCodeSpace Q.jointStabilizer) = 4 ∧
      eaStabilizerDistance hαβ Q.aliceStabilizer = 5 ∧
      stabilizerDistance hαβ Q.bobStabilizer = 3 := by
  let dx := binaryDualXOfGF4 cols7Part2
  let dz := binaryDualZOfGF4 cols7Part2
  have hxm : ∀ i : Fin 4, maskOfFun 7 (dx i) = xm7[i.1] := by decide
  have hzm : ∀ i : Fin 4, maskOfFun 7 (dz i) = zm7[i.1] := by decide
  have hgm : ∀ i : Fin 4, sympMask dx dz i = gm7[i.1] :=
    hgm_of_masks dx dz xm7 zm7 gm7 rfl rfl rfl hxm hzm rfl
  let wit : Fin 4 → ZMod 2 := ![1, 0, 1, 0]
  have hwm : maskOfFun 4 wit = 5 := by decide
  let cidx : Fin 4 → Fin 4 := ![0, 1, 2, 3]
  exact combine_gf4_binary hαβ rfl rfl rfl cols7Part2
    (hli_of_masks dx dz xm7 zm7 rfl rfl hxm hzm rfl)
    Fin.elim0 (by decide) (by decide) cidx
    (hcomp_of_submasks dx dz gm7 rfl hgm cidx [0, 1, 2, 3] rfl (by decide) rfl)
    (hdist_of_masks dx dz xm7 zm7 gm7 rfl rfl rfl hxm hzm hgm rfl)
    wit (hwit_nonrad_of_masks dx dz gm7 rfl hgm wit 5 hwm rfl)
    (hwit_wt_of_masks dx dz xm7 zm7 rfl rfl hxm hzm wit 5 hwm rfl)
    (exists_bob_11_5_3_binary hαβ)

/-- **Proposition 4.2(2), Code 2**: constructive existence of a faithful properly matching
combination EAQECC-Ne `[[8, 2, 5; 4]]_2 + [[10, 4, 3]]_2`. -/
theorem proposition_4_2_part2_case2 {I : Type*} [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod 2) (ZMod 2)} (hαβ : FiniteField.IsTraceDualBasis 2 α β) :
    ∃ Q : EAQECCNe hαβ (Fin 8) (Fin 10),
      IsFaithfulMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      IsProperlyMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      Q.numEbits = 4 ∧ Q.bobLogicalDim = 4 ∧ Q.codeDim = 2 ∧
      Module.finrank ℂ (stabilizerCodeSpace Q.jointStabilizer) = 4 ∧
      eaStabilizerDistance hαβ Q.aliceStabilizer = 5 ∧
      stabilizerDistance hαβ Q.bobStabilizer = 3 := by
  let dx := binaryDualXOfGF4 cols8Part2
  let dz := binaryDualZOfGF4 cols8Part2
  have hxm : ∀ i : Fin 6, maskOfFun 8 (dx i) = xm8[i.1] := by decide
  have hzm : ∀ i : Fin 6, maskOfFun 8 (dz i) = zm8[i.1] := by decide
  have hgm : ∀ i : Fin 6, sympMask dx dz i = gm8[i.1] :=
    hgm_of_masks dx dz xm8 zm8 gm8 rfl rfl rfl hxm hzm rfl
  let radC : Fin 2 → Fin 6 → ZMod 2 := ![ ![1, 0, 1, 0, 0, 0], ![0, 1, 0, 1, 0, 0] ]
  have hrm : ∀ k' : Fin 2, maskOfFun 6 (radC k') = ([5, 10] : List ℕ)[k'.1] := by decide
  let wit : Fin 6 → ZMod 2 := ![1, 0, 0, 0, 0, 0]
  have hwm : maskOfFun 6 wit = 1 := by decide
  let cidx : Fin 4 → Fin 6 := ![0, 1, 4, 5]
  exact combine_gf4_binary hαβ rfl rfl rfl cols8Part2
    (hli_of_masks dx dz xm8 zm8 rfl rfl hxm hzm rfl)
    radC (fun a ha ↦ hli_of_masks radC radC [5, 10] [5, 10] rfl rfl hrm hrm rfl a ha ha)
    (hrad_orth_of_masks dx dz gm8 rfl hgm radC [5, 10] rfl hrm rfl)
    cidx (hcomp_of_submasks dx dz gm8 rfl hgm cidx [0, 1, 4, 5] rfl (by decide) rfl)
    (hdist_of_masks dx dz xm8 zm8 gm8 rfl rfl rfl hxm hzm hgm rfl)
    wit (hwit_nonrad_of_masks dx dz gm8 rfl hgm wit 1 hwm rfl)
    (hwit_wt_of_masks dx dz xm8 zm8 rfl rfl hxm hzm wit 1 hwm rfl)
    (exists_bob_10_4_3_binary hαβ)

/-- **Proposition 4.2(2), Code 3**: constructive existence of a faithful properly matching
combination EAQECC-Ne `[[9, 2, 5; 3]]_2 + [[8, 3, 3]]_2`. -/
theorem proposition_4_2_part2_case3 {I : Type*} [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod 2) (ZMod 2)} (hαβ : FiniteField.IsTraceDualBasis 2 α β) :
    ∃ Q : EAQECCNe hαβ (Fin 9) (Fin 8),
      IsFaithfulMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      IsProperlyMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      Q.numEbits = 3 ∧ Q.bobLogicalDim = 3 ∧ Q.codeDim = 2 ∧
      Module.finrank ℂ (stabilizerCodeSpace Q.jointStabilizer) = 4 ∧
      eaStabilizerDistance hαβ Q.aliceStabilizer = 5 ∧
      stabilizerDistance hαβ Q.bobStabilizer = 3 := by
  let dx := binaryDualXOfGF4 cols9aPart2
  let dz := binaryDualZOfGF4 cols9aPart2
  have hxm : ∀ i : Fin 8, maskOfFun 9 (dx i) = xm9a[i.1] := by decide
  have hzm : ∀ i : Fin 8, maskOfFun 9 (dz i) = zm9a[i.1] := by decide
  have hgm : ∀ i : Fin 8, sympMask dx dz i = gm9a[i.1] :=
    hgm_of_masks dx dz xm9a zm9a gm9a rfl rfl rfl hxm hzm rfl
  let radC : Fin 4 → Fin 8 → ZMod 2 :=
    ![ ![1, 1, 1, 0, 0, 0, 0, 0], ![1, 0, 0, 1, 0, 0, 0, 0],
       ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0] ]
  have hrm : ∀ k' : Fin 4, maskOfFun 8 (radC k') = ([7, 9, 16, 32] : List ℕ)[k'.1] := by decide
  let wit : Fin 8 → ZMod 2 := ![1, 0, 0, 0, 0, 0, 0, 0]
  have hwm : maskOfFun 8 wit = 1 := by decide
  let cidx : Fin 4 → Fin 8 := ![0, 1, 6, 7]
  exact combine_gf4_binary hαβ rfl rfl rfl cols9aPart2
    (hli_of_masks dx dz xm9a zm9a rfl rfl hxm hzm rfl)
    radC (fun a ha ↦ hli_of_masks radC radC [7, 9, 16, 32] [7, 9, 16,
      32] rfl rfl hrm hrm rfl a ha ha)
    (hrad_orth_of_masks dx dz gm9a rfl hgm radC [7, 9, 16, 32] rfl hrm rfl)
    cidx (hcomp_of_submasks dx dz gm9a rfl hgm cidx [0, 1, 6, 7] rfl (by decide) rfl)
    (hdist_of_masks dx dz xm9a zm9a gm9a rfl rfl rfl hxm hzm hgm rfl)
    wit (hwit_nonrad_of_masks dx dz gm9a rfl hgm wit 1 hwm rfl)
    (hwit_wt_of_masks dx dz xm9a zm9a rfl rfl hxm hzm wit 1 hwm rfl)
    (exists_bob_8_3_3_binary hαβ)

/-- **Proposition 4.2(2), Code 4**: constructive existence of a faithful properly matching
combination EAQECC-Ne `[[10, 2, 6; 4]]_2 + [[10, 4, 3]]_2`. -/
theorem proposition_4_2_part2_case4 {I : Type*} [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod 2) (ZMod 2)} (hαβ : FiniteField.IsTraceDualBasis 2 α β) :
    ∃ Q : EAQECCNe hαβ (Fin 10) (Fin 10),
      IsFaithfulMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      IsProperlyMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      Q.numEbits = 4 ∧ Q.bobLogicalDim = 4 ∧ Q.codeDim = 2 ∧
      Module.finrank ℂ (stabilizerCodeSpace Q.jointStabilizer) = 4 ∧
      eaStabilizerDistance hαβ Q.aliceStabilizer = 6 ∧
      stabilizerDistance hαβ Q.bobStabilizer = 3 := by
  let dx := binaryDualXOfGF4 cols10Part2
  let dz := binaryDualZOfGF4 cols10Part2
  have hxm : ∀ i : Fin 8, maskOfFun 10 (dx i) = xm10[i.1] := by decide
  have hzm : ∀ i : Fin 8, maskOfFun 10 (dz i) = zm10[i.1] := by decide
  have hgm : ∀ i : Fin 8, sympMask dx dz i = gm10[i.1] :=
    hgm_of_masks dx dz xm10 zm10 gm10 rfl rfl rfl hxm hzm rfl
  let radC : Fin 4 → Fin 8 → ZMod 2 :=
    ![ ![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0],
       ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0] ]
  have hrm : ∀ k' : Fin 4, maskOfFun 8 (radC k') = ([1, 2, 4, 8] : List ℕ)[k'.1] := by decide
  let wit : Fin 8 → ZMod 2 := ![0, 1, 0, 0, 0, 0, 1, 0]
  have hwm : maskOfFun 8 wit = 66 := by decide
  let cidx : Fin 4 → Fin 8 := ![4, 5, 6, 7]
  exact combine_gf4_binary hαβ rfl rfl rfl cols10Part2
    (hli_of_masks dx dz xm10 zm10 rfl rfl hxm hzm rfl)
    radC (fun a ha ↦ hli_of_masks radC radC [1, 2, 4, 8] [1, 2, 4, 8] rfl rfl hrm hrm rfl a ha ha)
    (hrad_orth_of_masks dx dz gm10 rfl hgm radC [1, 2, 4, 8] rfl hrm rfl)
    cidx (hcomp_of_submasks dx dz gm10 rfl hgm cidx [4, 5, 6, 7] rfl (by decide) rfl)
    (hdist_of_masks dx dz xm10 zm10 gm10 rfl rfl rfl hxm hzm hgm rfl)
    wit (hwit_nonrad_of_masks dx dz gm10 rfl hgm wit 66 hwm rfl)
    (hwit_wt_of_masks dx dz xm10 zm10 rfl rfl hxm hzm wit 66 hwm rfl)
    (exists_bob_10_4_3_binary hαβ)

/-- **Proposition 4.2(2), Code 5**: constructive existence of a faithful properly matching
combination EAQECC-Ne `[[9, 3, 6; 6]]_2 + [[12, 6, 3]]_2`. -/
theorem proposition_4_2_part2_case5 {I : Type*} [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod 2) (ZMod 2)} (hαβ : FiniteField.IsTraceDualBasis 2 α β) :
    ∃ Q : EAQECCNe hαβ (Fin 9) (Fin 12),
      IsFaithfulMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      IsProperlyMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      Q.numEbits = 6 ∧ Q.bobLogicalDim = 6 ∧ Q.codeDim = 3 ∧
      Module.finrank ℂ (stabilizerCodeSpace Q.jointStabilizer) = 8 ∧
      eaStabilizerDistance hαβ Q.aliceStabilizer = 6 ∧
      stabilizerDistance hαβ Q.bobStabilizer = 3 := by
  let dx := binaryDualXOfGF4 cols9bPart2
  let dz := binaryDualZOfGF4 cols9bPart2
  have hxm : ∀ i : Fin 6, maskOfFun 9 (dx i) = xm9b[i.1] := by decide
  have hzm : ∀ i : Fin 6, maskOfFun 9 (dz i) = zm9b[i.1] := by decide
  have hgm : ∀ i : Fin 6, sympMask dx dz i = gm9b[i.1] :=
    hgm_of_masks dx dz xm9b zm9b gm9b rfl rfl rfl hxm hzm rfl
  let wit : Fin 6 → ZMod 2 := ![1, 0, 0, 0, 0, 0]
  have hwm : maskOfFun 6 wit = 1 := by decide
  exact combine_gf4_binary hαβ rfl rfl rfl cols9bPart2
    (hli_of_masks dx dz xm9b zm9b rfl rfl hxm hzm rfl)
    Fin.elim0 (by decide) (by decide) id (hcomp_of_masks dx dz gm9b rfl hgm rfl)
    (hdist_of_masks dx dz xm9b zm9b gm9b rfl rfl rfl hxm hzm hgm rfl)
    wit (hwit_nonrad_of_masks dx dz gm9b rfl hgm wit 1 hwm rfl)
    (hwit_wt_of_masks dx dz xm9b zm9b rfl rfl hxm hzm wit 1 hwm rfl)
    (exists_bob_12_6_3_binary hαβ)

/-- **Proposition 4.2(2), Code 6**: constructive existence of a faithful properly matching
combination EAQECC-Ne `[[13, 3, 9; 10]]_2 + [[16, 10, 3]]_2`. -/
theorem proposition_4_2_part2_case6 {I : Type*} [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod 2) (ZMod 2)} (hαβ : FiniteField.IsTraceDualBasis 2 α β) :
    ∃ Q : EAQECCNe hαβ (Fin 13) (Fin 16),
      IsFaithfulMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      IsProperlyMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      Q.numEbits = 10 ∧ Q.bobLogicalDim = 10 ∧ Q.codeDim = 3 ∧
      Module.finrank ℂ (stabilizerCodeSpace Q.jointStabilizer) = 8 ∧
      eaStabilizerDistance hαβ Q.aliceStabilizer = 9 ∧
      stabilizerDistance hαβ Q.bobStabilizer = 3 := by
  let dx := binaryDualXOfGF4 cols13Part2
  let dz := binaryDualZOfGF4 cols13Part2
  have hxm : ∀ i : Fin 6, maskOfFun 13 (dx i) = xm13[i.1] := by decide
  have hzm : ∀ i : Fin 6, maskOfFun 13 (dz i) = zm13[i.1] := by decide
  have hgm : ∀ i : Fin 6, sympMask dx dz i = gm13[i.1] :=
    hgm_of_masks dx dz xm13 zm13 gm13 rfl rfl rfl hxm hzm rfl
  let wit : Fin 6 → ZMod 2 := ![0, 0, 1, 0, 0, 0]
  have hwm : maskOfFun 6 wit = 4 := by decide
  exact combine_gf4_binary hαβ rfl rfl rfl cols13Part2
    (hli_of_masks dx dz xm13 zm13 rfl rfl hxm hzm rfl)
    Fin.elim0 (by decide) (by decide) id (hcomp_of_masks dx dz gm13 rfl hgm rfl)
    (hdist_of_masks dx dz xm13 zm13 gm13 rfl rfl rfl hxm hzm hgm rfl)
    wit (hwit_nonrad_of_masks dx dz gm13 rfl hgm wit 4 hwm rfl)
    (hwit_wt_of_masks dx dz xm13 zm13 rfl rfl hxm hzm wit 4 hwm rfl)
    (exists_bob_16_10_3_binary hαβ)

/-- **Proposition 4.2(2), Code 7**: constructive existence of a faithful properly matching
combination EAQECC-Ne `[[12, 4, 7; 8]]_2 + [[14, 8, 3]]_2`. -/
theorem proposition_4_2_part2_case7 {I : Type*} [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod 2) (ZMod 2)} (hαβ : FiniteField.IsTraceDualBasis 2 α β) :
    ∃ Q : EAQECCNe hαβ (Fin 12) (Fin 14),
      IsFaithfulMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      IsProperlyMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      Q.numEbits = 8 ∧ Q.bobLogicalDim = 8 ∧ Q.codeDim = 4 ∧
      Module.finrank ℂ (stabilizerCodeSpace Q.jointStabilizer) = 16 ∧
      eaStabilizerDistance hαβ Q.aliceStabilizer = 7 ∧
      stabilizerDistance hαβ Q.bobStabilizer = 3 := by
  let dx := binaryDualXOfGF4 cols12Part2
  let dz := binaryDualZOfGF4 cols12Part2
  have hxm : ∀ i : Fin 8, maskOfFun 12 (dx i) = xm12[i.1] := by decide
  have hzm : ∀ i : Fin 8, maskOfFun 12 (dz i) = zm12[i.1] := by decide
  have hgm : ∀ i : Fin 8, sympMask dx dz i = gm12[i.1] :=
    hgm_of_masks dx dz xm12 zm12 gm12 rfl rfl rfl hxm hzm rfl
  let wit : Fin 8 → ZMod 2 := ![1, 0, 0, 0, 0, 0, 0, 0]
  have hwm : maskOfFun 8 wit = 1 := by decide
  exact combine_gf4_binary hαβ rfl rfl rfl cols12Part2
    (hli_of_masks dx dz xm12 zm12 rfl rfl hxm hzm rfl)
    Fin.elim0 (by decide) (by decide) id (hcomp_of_masks dx dz gm12 rfl hgm rfl)
    (hdist_of_masks dx dz xm12 zm12 gm12 rfl rfl rfl hxm hzm hgm rfl)
    wit (hwit_nonrad_of_masks dx dz gm12 rfl hgm wit 1 hwm rfl)
    (hwit_wt_of_masks dx dz xm12 zm12 rfl rfl hxm hzm wit 1 hwm rfl)
    (exists_bob_14_8_3_binary hαβ)

/-- **Unconditional Joint Non-Vacuity Witness** (`[[7, 2, 5; 5]]_2 + [[11, 5, 3]]_2`):
explicit construction of an inhabited `EAQECCNe` with `codeDim = 2`, `numEbits = 5`,
`bobLogicalDim = 5`, joint stabilizer code-space dimension `4`, `eaStabilizerDistance = 5`, and
`stabilizerDistance hαβ Q.bobStabilizer = 3`. -/
theorem exists_concrete_7_2_5_5_plus_11_5_3_binary {I : Type*} [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod 2) (ZMod 2)} (hαβ : FiniteField.IsTraceDualBasis 2 α β) :
    ∃ Q : EAQECCNe hαβ (Fin 7) (Fin 11),
      IsFaithfulMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      IsProperlyMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      Q.numEbits = 5 ∧ Q.bobLogicalDim = 5 ∧ Q.codeDim = 2 ∧
      Module.finrank ℂ (stabilizerCodeSpace Q.jointStabilizer) = 4 ∧
      eaStabilizerDistance hαβ Q.aliceStabilizer = 5 ∧
      stabilizerDistance hαβ Q.bobStabilizer = 3 :=
  proposition_4_2_part2_case1 hαβ

end Part2

end Papers.arxiv_2605_23119
