module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofia Lambropoulou, Lucrezia Beatrice
   Lorenzi, "On pure braids and bonded braids", arXiv:2609.35340 (v1),
   https://arxiv.org/abs/2609.35340. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35340.TightSingular

/-!
# Section 6.3: Irredundant Presentations and One-Sided Far Commutation

This module formalizes Section 6.3 of Lambropoulou and Lorenzi, *On pure braids and bonded braids*
(`arXiv:2609.35340v1`), together with the equivalence between the one-sided and two-sided far
commutation relations in Section 6.1, under standard Lean axioms over `TightSingular`:

1. **Shift-word conjugation and one-sided far commutation** (`tightShiftWord`,
   `tightBond_eq_conj_tightShiftWord`, `tight_bond_sigma_comm_of_oneSided`,
   `tightBondedLiftOfOneSided`): iterative braiding words conjugating $b_0$ to $b_i$, proving that
   one-sided far commutation $b_i \sigma_j = \sigma_j b_i$ ($i + 2 \le j$) together with the braid
   relations and left slide relation automatically yields two-sided far commutation for both
   $\sigma_j$ and $\sigma_j^{-1}$.
2. **Irredundant single-bond presentation** (`IrredundantTightMonoid n`, `irredundantTightEquiv`):
   monoid presentation on $\sigma_i, \sigma_i^{-1}$ and a single tight bond $b_0$, proved
   isomorphic to `TightBondedBraidMonoid n` for `2 ≤ n`.
3. **Irredundant single-crossing singular presentation** (`IrredundantSingularMonoid n`,
   `irredundantSingularToTightEquiv`, `irredundantSingularEquiv`): monoid presentation on
   $\sigma_i, \sigma_i^{-1}$ and a single singular crossing $\tau_0$, proved unconditionally
   isomorphic to `IrredundantTightMonoid n` for all `n : ℕ` and isomorphic to
   `SingularBraidMonoid n` for `2 ≤ n`.

## Main declarations

- `tightShiftWord`, `tightBond_eq_conj_tightShiftWord`: shift words and conjugation formula for
  tight bonds.
- `tight_bond_sigma_comm_of_oneSided`, `tightBondedLiftOfOneSided`: equivalence of one-sided and
  two-sided far commutation in the tight bonded braid monoid.
- `IrredundantTightGen`, `IrredundantTightRel`, `IrredundantTightMonoid`, `irredundantTightSigma`,
  `irredundantTightSigmaInv`, `irredundantTightBondOne`, `irredundantTightLift`,
  `irredundantTightHom_ext`, `ofBraidToIrredundantTight`, `irredundantTightEquiv`.
- `IrredundantSingularGen`, `IrredundantSingularRel`, `IrredundantSingularMonoid`,
  `irredundantSingularSigma`, `irredundantSingularSigmaInv`, `singularTauOne`,
  `irredundantSingularLift`, `irredundantSingularHom_ext`, `ofBraidToIrredundantSingular`,
  `irredundantSingularToTightEquiv`, `irredundantSingularEquiv`.

## Source correspondence

- `\label{tBB}` (line 1900): `tight_bond_sigma_comm_of_oneSided`, `tightBondedLiftOfOneSided`.
- `\label{thm:tightbonded}`: `tightShiftWord`, `tightBond_eq_conj_tightShiftWord`,
  `IrredundantTightGen`, `IrredundantTightRel`, `IrredundantTightMonoid`, `irredundantTightEquiv`.
- `\label{irredsing}`: `IrredundantSingularGen`, `IrredundantSingularRel`,
  `IrredundantSingularMonoid`, `irredundantSingularToTightEquiv`, `irredundantSingularEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_35340

open TauCeti BraidGroup

/-- In any monoid, if `x` commutes with `u` and `u` has two-sided inverse `uInv`, then `x`
commutes with `uInv`. -/
private lemma commute_inv_of_commute {M : Type*} [Monoid M] {x u uInv : M}
    (hcomm : x * u = u * x) (hmul : u * uInv = 1) (hinv : uInv * u = 1) :
    x * uInv = uInv * x := by
  calc x * uInv
      = (uInv * u) * x * uInv := by rw [hinv, one_mul]
    _ = uInv * (u * x) * uInv := by simp only [mul_assoc]
    _ = uInv * (x * u) * uInv := by rw [hcomm]
    _ = uInv * x * (u * uInv) := by simp only [mul_assoc]
    _ = uInv * x := by rw [hmul, mul_one]

section TightShift

/-- Iterative braiding word `(σ_1 σ_0) ⋯ (σ_k σ_{k-1})` in `BraidGroup n` conjugating `b_0` to
`b_k`. -/
def tightShiftWord (n : ℕ) (_hn : 2 ≤ n) : ℕ → BraidGroup n
  | 0 => 1
  | k + 1 => tightShiftWord n _hn k *
      if h : k + 1 < n - 1 then sigma ⟨k + 1, h⟩ * sigma ⟨k, by omega⟩ else 1

/-- Base case of `tightShiftWord` at index `0`. -/
@[simp]
theorem tightShiftWord_zero (n : ℕ) (hn : 2 ≤ n) : tightShiftWord n hn 0 = 1 := by
  rw [tightShiftWord]

/-- Recursive equation for `tightShiftWord` at `k + 1`. -/
theorem tightShiftWord_succ (n : ℕ) (hn : 2 ≤ n) (k : ℕ) :
    tightShiftWord n hn (k + 1) = tightShiftWord n hn k *
      if h : k + 1 < n - 1 then sigma ⟨k + 1, h⟩ * sigma ⟨k, by omega⟩ else 1 := by
  rw [tightShiftWord]

/-- Recursive equation for `tightShiftWord` at `k + 1` when `k + 1 < n - 1`. -/
theorem tightShiftWord_succ_of_lt {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk : k + 1 < n - 1) :
    tightShiftWord n hn (k + 1) =
      tightShiftWord n hn k * (sigma ⟨k + 1, hk⟩ * sigma ⟨k, by omega⟩) := by
  rw [tightShiftWord_succ, dite_eq_left_of_eq_true (eq_true hk)]

private lemma commute_tightShiftWord_sigma {n : ℕ} (hn : 2 ≤ n) {k : ℕ} {m : Fin (n - 1)}
    (hk : k + 2 ≤ m.1) : Commute (tightShiftWord n hn k) (sigma m) := by
  induction k with
  | zero =>
    rw [tightShiftWord_zero]
    exact Commute.one_left _
  | succ k ih =>
    rw [tightShiftWord_succ]
    refine (ih (by omega)).mul_left ?_
    split_ifs with h
    · refine Commute.mul_left ?_ ?_
      · exact sigma_mul_sigma_comm (Or.inl (by simp; omega))
      · exact sigma_mul_sigma_comm (Or.inl (by simp; omega))
    · exact Commute.one_left _

private lemma tightShiftWord_mul_sigma_eq {n : ℕ} (hn : 2 ≤ n) {j : ℕ} (hj : j + 2 < n - 1) :
    tightShiftWord n hn (j + 2) * sigma ⟨j, by omega⟩ =
      sigma ⟨j + 2, hj⟩ * tightShiftWord n hn (j + 2) := by
  have h1 : j + 1 < n - 1 := by omega
  rw [tightShiftWord_succ_of_lt hn hj, tightShiftWord_succ_of_lt hn h1]
  have hc : tightShiftWord n hn j * sigma ⟨j + 2, hj⟩ =
      sigma ⟨j + 2, hj⟩ * tightShiftWord n hn j :=
    (commute_tightShiftWord_sigma hn (m := ⟨j + 2, hj⟩) (le_refl _)).eq
  calc tightShiftWord n hn j * (sigma ⟨j + 1, h1⟩ * sigma ⟨j, by omega⟩) *
          (sigma ⟨j + 2, hj⟩ * sigma ⟨j + 1, h1⟩) * sigma ⟨j, by omega⟩
      = tightShiftWord n hn j * ((sigma ⟨j + 1, h1⟩ * sigma ⟨j, by omega⟩) *
          (sigma ⟨j + 2, hj⟩ * sigma ⟨j + 1, h1⟩) * sigma ⟨j, by omega⟩) := by
            simp only [mul_assoc]
    _ = tightShiftWord n hn j * (sigma ⟨j + 2, hj⟩ *
          ((sigma ⟨j + 1, h1⟩ * sigma ⟨j, by omega⟩) *
            (sigma ⟨j + 2, hj⟩ * sigma ⟨j + 1, h1⟩))) := by
            rw [braid_shift_two_sigma j hj]
    _ = (tightShiftWord n hn j * sigma ⟨j + 2, hj⟩) *
          ((sigma ⟨j + 1, h1⟩ * sigma ⟨j, by omega⟩) *
            (sigma ⟨j + 2, hj⟩ * sigma ⟨j + 1, h1⟩)) := by simp only [mul_assoc]
    _ = sigma ⟨j + 2, hj⟩ * (tightShiftWord n hn j *
          (sigma ⟨j + 1, h1⟩ * sigma ⟨j, by omega⟩) *
          (sigma ⟨j + 2, hj⟩ * sigma ⟨j + 1, h1⟩)) := by rw [hc]; simp only [mul_assoc]

private lemma tightShiftWord_mul_sigma_eq_of_le {n : ℕ} (hn : 2 ≤ n) {j k : ℕ}
    (hj2 : j + 2 ≤ k) (hk : k < n - 1) :
    tightShiftWord n hn k * sigma ⟨j, by omega⟩ =
      sigma ⟨j + 2, by omega⟩ * tightShiftWord n hn k := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj2
  induction d generalizing k with
  | zero =>
    obtain rfl : k = j + 2 := by omega
    exact tightShiftWord_mul_sigma_eq hn hk
  | succ d ih =>
    have hkd : j + 2 + d < n - 1 := by omega
    have hih := ih (k := j + 2 + d) (by omega) hkd rfl
    have hk1 : j + 2 + d + 1 < n - 1 := by omega
    obtain rfl : k = j + 2 + d + 1 := by omega
    have hstep :
        Commute (sigma ⟨j + 2 + d + 1, hk1⟩ * sigma ⟨j + 2 + d, hkd⟩)
          (sigma ⟨j, by omega⟩) := by
      refine Commute.mul_left ?_ ?_
      · exact sigma_mul_sigma_comm (Or.inr (by dsimp; omega))
      · exact sigma_mul_sigma_comm (Or.inr (by dsimp; omega))
    rw [tightShiftWord_succ_of_lt hn hk1, mul_assoc, hstep.eq, ← mul_assoc, hih, mul_assoc]

/-- Iterative conjugation formula expressing every tight bond `b_i` in `TightBondedBraidMonoid n`
as a conjugate of the first tight bond `b_0` by `tightShiftWord n hn i.1`. -/
theorem tightBond_eq_conj_tightShiftWord {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    tightBond i =
      ofBraidToTight n (tightShiftWord n hn i.1)⁻¹ *
        tightBond ⟨0, by omega⟩ *
        ofBraidToTight n (tightShiftWord n hn i.1) := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero =>
    simp only [tightShiftWord_zero, inv_one, map_one, one_mul, mul_one]
  | succ k ih =>
    have hk' : k < n - 1 := by omega
    have hih := ih hk'
    have hadj := tightBond_adj_left k hk
    have hw : tightShiftWord n hn (k + 1) =
        tightShiftWord n hn k * (sigma ⟨k + 1, hk⟩ * sigma ⟨k, hk'⟩) :=
      tightShiftWord_succ_of_lt hn hk
    let step : BraidGroup n := sigma ⟨k + 1, hk⟩ * sigma ⟨k, hk'⟩
    have hstep : ofBraidToTight n step = tightSigma ⟨k + 1, hk⟩ * tightSigma ⟨k, hk'⟩ := by
      simp [step]
    have hlinv : ofBraidToTight n step⁻¹ * ofBraidToTight n step = 1 := by
      rw [← map_mul, inv_mul_cancel, map_one]
    calc tightBond ⟨k + 1, hk⟩
        = (ofBraidToTight n step⁻¹ * ofBraidToTight n step) * tightBond ⟨k + 1, hk⟩ := by
            rw [hlinv, one_mul]
      _ = ofBraidToTight n step⁻¹ *
            (tightSigma ⟨k + 1, hk⟩ * tightSigma ⟨k, hk'⟩ * tightBond ⟨k + 1, hk⟩) := by
            rw [hstep]; simp only [mul_assoc]
      _ = ofBraidToTight n step⁻¹ * tightBond ⟨k, hk'⟩ * ofBraidToTight n step := by
            rw [← hadj, hstep]; simp only [mul_assoc]
      _ = ofBraidToTight n step⁻¹ *
            (ofBraidToTight n (tightShiftWord n hn k)⁻¹ * tightBond ⟨0, by omega⟩ *
              ofBraidToTight n (tightShiftWord n hn k)) *
            ofBraidToTight n step := by rw [hih]
      _ = ofBraidToTight n (tightShiftWord n hn (k + 1))⁻¹ * tightBond ⟨0, by omega⟩ *
            ofBraidToTight n (tightShiftWord n hn (k + 1)) := by
            rw [hw]; simp only [step, mul_inv_rev, map_mul, mul_assoc]

end TightShift

section OneSidedFarCommutation

/-- In any monoid equipped with crossings `s, sInv` and tight bonds `b` satisfying the Artin braid
relations, the left adjacent slide relation, and one-sided far commutation
`i.1 + 2 ≤ j.1 → b i * s j = s j * b i`, full two-sided far commutation holds automatically for
both `s` and `sInv`. -/
theorem tight_bond_sigma_comm_of_oneSided {n : ℕ} {M : Type*} [Monoid M]
    (s sInv b : Fin (n - 1) → M)
    (hmul : ∀ i, s i * sInv i = 1)
    (hinv : ∀ i, sInv i * s i = 1)
    (hbraid_comm : ∀ {i j : Fin (n - 1)},
      i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1 → s i * s j = s j * s i)
    (hbraid_adj : ∀ (i : ℕ) (hi : i + 1 < n - 1),
      s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ =
        s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩)
    (hbond_adj_left : ∀ (i : ℕ) (hi : i + 1 < n - 1),
      b ⟨i, by omega⟩ * s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ =
        s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ * b ⟨i + 1, hi⟩)
    (hcomm_lt : ∀ {i j : Fin (n - 1)}, i.1 + 2 ≤ j.1 → b i * s j = s j * b i) :
    (∀ {i j : Fin (n - 1)}, i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1 → b i * s j = s j * b i) ∧
      (∀ {i j : Fin (n - 1)}, i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1 → b i * sInv j = sInv j * b i) := by
  have hpos : ∀ {i j : Fin (n - 1)},
      i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1 → b i * s j = s j * b i := by
    intro i j hij
    by_cases hn : 2 ≤ n
    · let φ : BraidGroup n →* M := braidHomOfUnits s sInv hmul hinv hbraid_comm hbraid_adj
      have hb_conj : ∀ (k : ℕ) (hk : k < n - 1),
          b ⟨k, hk⟩ =
            φ (tightShiftWord n hn k)⁻¹ * b ⟨0, by omega⟩ * φ (tightShiftWord n hn k) := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          have hk' : k < n - 1 := by omega
          let step : BraidGroup n := sigma ⟨k + 1, hk⟩ * sigma ⟨k, hk'⟩
          have hstep : φ step = s ⟨k + 1, hk⟩ * s ⟨k, hk'⟩ := by simp [φ, step]
          have hlinv : φ step⁻¹ * φ step = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
          have hstep_b : b ⟨k + 1, hk⟩ = φ step⁻¹ * b ⟨k, hk'⟩ * φ step := by
            calc b ⟨k + 1, hk⟩
                = (φ step⁻¹ * φ step) * b ⟨k + 1, hk⟩ := by rw [hlinv, one_mul]
              _ = φ step⁻¹ * (s ⟨k + 1, hk⟩ * s ⟨k, hk'⟩ * b ⟨k + 1, hk⟩) := by
                    rw [hstep]; simp only [mul_assoc]
              _ = φ step⁻¹ * b ⟨k, hk'⟩ * φ step := by
                    rw [← hbond_adj_left k hk, hstep]; simp only [mul_assoc]
          rw [hstep_b, ih hk', tightShiftWord_succ_of_lt hn hk]
          simp only [step, mul_inv_rev, map_mul, mul_assoc]
      rcases hij with hlt | hgt
      · exact hcomm_lt hlt
      · have hj2 : j.1 + 2 < n - 1 := by omega
        let w : M := φ (tightShiftWord n hn i.1)
        let wInv : M := φ (tightShiftWord n hn i.1)⁻¹
        have hφw : w * s j = s ⟨j.1 + 2, hj2⟩ * w := by
          simpa [w, φ] using congrArg φ (tightShiftWord_mul_sigma_eq_of_le hn hgt i.isLt)
        have hwmul : w * wInv = 1 := by
          change φ (tightShiftWord n hn i.1) * φ (tightShiftWord n hn i.1)⁻¹ = 1
          rw [← map_mul, mul_inv_cancel, map_one]
        have hwinv : wInv * w = 1 := by
          change φ (tightShiftWord n hn i.1)⁻¹ * φ (tightShiftWord n hn i.1) = 1
          rw [← map_mul, inv_mul_cancel, map_one]
        have hsj : s j = wInv * s ⟨j.1 + 2, hj2⟩ * w := by
          calc s j = (wInv * w) * s j := by rw [hwinv, one_mul]
            _ = wInv * s ⟨j.1 + 2, hj2⟩ * w := by rw [mul_assoc, hφw]; simp only [mul_assoc]
        have hbi : b i = wInv * b ⟨0, by omega⟩ * w := by simpa using hb_conj i.1 i.isLt
        have h0 : b ⟨0, by omega⟩ * s ⟨j.1 + 2, hj2⟩ = s ⟨j.1 + 2, hj2⟩ * b ⟨0, by omega⟩ :=
          hcomm_lt (by simp)
        calc b i * s j
            = (wInv * b ⟨0, by omega⟩ * w) * (wInv * s ⟨j.1 + 2, hj2⟩ * w) := by
                rw [hbi, hsj]
          _ = wInv * (b ⟨0, by omega⟩ * s ⟨j.1 + 2, hj2⟩) * w := by
                simp only [mul_assoc]; rw [← mul_assoc w wInv, hwmul, one_mul]
          _ = (wInv * s ⟨j.1 + 2, hj2⟩ * w) * (wInv * b ⟨0, by omega⟩ * w) := by
                rw [h0]; simp only [mul_assoc]
                rw [← mul_assoc w wInv (b ⟨0, by omega⟩ * w), hwmul, one_mul]
          _ = s j * b i := by rw [← hsj, ← hbi]
    · exact absurd i.isLt (by omega)
  exact ⟨hpos, fun {i j} hij ↦ commute_inv_of_commute (hpos hij) (hmul j) (hinv j)⟩

/-- Universal property of `TightBondedBraidMonoid n` requiring only the one-sided positive far
commutation relation `i.1 + 2 ≤ j.1 → b i * s j = s j * b i` and positive self-commutation
`b i * s i = s i * b i`. -/
def tightBondedLiftOfOneSided {n : ℕ} {M : Type*} [Monoid M]
    (s sInv b : Fin (n - 1) → M)
    (hmul : ∀ i, s i * sInv i = 1)
    (hinv : ∀ i, sInv i * s i = 1)
    (hbraid_comm : ∀ {i j : Fin (n - 1)},
      i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1 → s i * s j = s j * s i)
    (hbraid_adj : ∀ (i : ℕ) (hi : i + 1 < n - 1),
      s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ =
        s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩)
    (hbond_comm : ∀ {i j : Fin (n - 1)},
      i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1 → b i * b j = b j * b i)
    (hbond_s_comm_lt : ∀ {i j : Fin (n - 1)}, i.1 + 2 ≤ j.1 → b i * s j = s j * b i)
    (hbond_s_self : ∀ i, b i * s i = s i * b i)
    (hbond_adj_left : ∀ (i : ℕ) (hi : i + 1 < n - 1),
      b ⟨i, by omega⟩ * s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ =
        s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ * b ⟨i + 1, hi⟩)
    (hbond_adj_right : ∀ (i : ℕ) (hi : i + 1 < n - 1),
      s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩ * b ⟨i, by omega⟩ =
        b ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩) :
    TightBondedBraidMonoid n →* M :=
  have hcomm := tight_bond_sigma_comm_of_oneSided s sInv b hmul hinv hbraid_comm hbraid_adj
    hbond_adj_left hcomm_lt
  tightBondedLift s sInv b hmul hinv hbraid_comm hbraid_adj hbond_comm hcomm.1 hcomm.2
    hbond_s_self (fun i ↦ commute_inv_of_commute (hbond_s_self i) (hmul i) (hinv i))
    hbond_adj_left hbond_adj_right
where
  hcomm_lt := @hbond_s_comm_lt

/-- Evaluation of `tightBondedLiftOfOneSided` on `tightSigma i`. -/
@[simp]
theorem tightBondedLiftOfOneSided_tightSigma {n : ℕ} {M : Type*} [Monoid M]
    (s sInv b : Fin (n - 1) → M)
    (hmul hinv hbraid_comm hbraid_adj hbond_comm hbond_s_comm_lt hbond_s_self
      hbond_adj_left hbond_adj_right)
    (i : Fin (n - 1)) :
    tightBondedLiftOfOneSided s sInv b hmul hinv hbraid_comm hbraid_adj hbond_comm
      hbond_s_comm_lt hbond_s_self hbond_adj_left hbond_adj_right (tightSigma i) = s i := by
  rw [tightBondedLiftOfOneSided, tightBondedLift_tightSigma]

/-- Evaluation of `tightBondedLiftOfOneSided` on `tightSigmaInv i`. -/
@[simp]
theorem tightBondedLiftOfOneSided_tightSigmaInv {n : ℕ} {M : Type*} [Monoid M]
    (s sInv b : Fin (n - 1) → M)
    (hmul hinv hbraid_comm hbraid_adj hbond_comm hbond_s_comm_lt hbond_s_self
      hbond_adj_left hbond_adj_right)
    (i : Fin (n - 1)) :
    tightBondedLiftOfOneSided s sInv b hmul hinv hbraid_comm hbraid_adj hbond_comm
      hbond_s_comm_lt hbond_s_self hbond_adj_left hbond_adj_right
      (tightSigmaInv i) = sInv i := by
  rw [tightBondedLiftOfOneSided, tightBondedLift_tightSigmaInv]

/-- Evaluation of `tightBondedLiftOfOneSided` on `tightBond i`. -/
@[simp]
theorem tightBondedLiftOfOneSided_tightBond {n : ℕ} {M : Type*} [Monoid M]
    (s sInv b : Fin (n - 1) → M)
    (hmul hinv hbraid_comm hbraid_adj hbond_comm hbond_s_comm_lt hbond_s_self
      hbond_adj_left hbond_adj_right)
    (i : Fin (n - 1)) :
    tightBondedLiftOfOneSided s sInv b hmul hinv hbraid_comm hbraid_adj hbond_comm
      hbond_s_comm_lt hbond_s_self hbond_adj_left hbond_adj_right (tightBond i) = b i := by
  rw [tightBondedLiftOfOneSided, tightBondedLift_tightBond]

end OneSidedFarCommutation

section IrredundantTight

/-- Generators for the single-bond irredundant presentation of the tight bonded braid monoid on
`n` strands: elementary crossings `σ i`, their inverses `σ i⁻¹`, and a single tight bond
`b_0`. -/
inductive IrredundantTightGen (n : ℕ) : Type
  | sigma (i : Fin (n - 1))
  | sigmaInv (i : Fin (n - 1))
  | bondOne
  deriving DecidableEq

/-- Defining relations for the irredundant single-bond presentation of `TightBondedBraidMonoid n`,
including two-sided monoid inverses for `σ i` and `σ i⁻¹`, Artin braid relations, and the four
single-bond relations. -/
inductive IrredundantTightRel (n : ℕ) :
    FreeMonoid (IrredundantTightGen n) → FreeMonoid (IrredundantTightGen n) → Prop
  | sigma_mul_inv (i : Fin (n - 1)) :
      IrredundantTightRel n (.of (.sigma i) * .of (.sigmaInv i)) 1
  | inv_mul_sigma (i : Fin (n - 1)) :
      IrredundantTightRel n (.of (.sigmaInv i) * .of (.sigma i)) 1
  | braid_comm {i j : Fin (n - 1)} (h : i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1) :
      IrredundantTightRel n (.of (.sigma i) * .of (.sigma j)) (.of (.sigma j) * .of (.sigma i))
  | braid_adj (i : ℕ) (hi : i + 1 < n - 1) :
      IrredundantTightRel n
        (.of (.sigma ⟨i, by omega⟩) * .of (.sigma ⟨i + 1, hi⟩) * .of (.sigma ⟨i, by omega⟩))
        (.of (.sigma ⟨i + 1, hi⟩) * .of (.sigma ⟨i, by omega⟩) * .of (.sigma ⟨i + 1, hi⟩))
  | bondOne_comm_conj (hn : 4 ≤ n) :
      IrredundantTightRel n
        (.of .bondOne *
          ((.of (.sigmaInv ⟨1, by omega⟩) * .of (.sigmaInv ⟨2, by omega⟩) *
            .of (.sigmaInv ⟨0, by omega⟩) * .of (.sigmaInv ⟨1, by omega⟩)) *
           .of .bondOne *
           (.of (.sigma ⟨1, by omega⟩) * .of (.sigma ⟨0, by omega⟩) *
            .of (.sigma ⟨2, by omega⟩) * .of (.sigma ⟨1, by omega⟩))))
        (((.of (.sigmaInv ⟨1, by omega⟩) * .of (.sigmaInv ⟨2, by omega⟩) *
           .of (.sigmaInv ⟨0, by omega⟩) * .of (.sigmaInv ⟨1, by omega⟩)) *
          .of .bondOne *
          (.of (.sigma ⟨1, by omega⟩) * .of (.sigma ⟨0, by omega⟩) *
           .of (.sigma ⟨2, by omega⟩) * .of (.sigma ⟨1, by omega⟩))) *
         .of .bondOne)
  | bondOne_sigma_comm (j : Fin (n - 1)) (hj : 2 ≤ j.1) :
      IrredundantTightRel n (.of .bondOne * .of (.sigma j)) (.of (.sigma j) * .of .bondOne)
  | bondOne_sigma_zero (hn : 2 ≤ n) :
      IrredundantTightRel n
        (.of .bondOne * .of (.sigma ⟨0, by omega⟩))
        (.of (.sigma ⟨0, by omega⟩) * .of .bondOne)
  | bondOne_comm_conj_adj (hn : 3 ≤ n) :
      IrredundantTightRel n
        (.of .bondOne *
          ((.of (.sigma ⟨1, by omega⟩) * .of (.sigma ⟨0, by omega⟩)) *
           (.of (.sigma ⟨0, by omega⟩) * .of (.sigma ⟨1, by omega⟩))))
        (((.of (.sigma ⟨1, by omega⟩) * .of (.sigma ⟨0, by omega⟩)) *
          (.of (.sigma ⟨0, by omega⟩) * .of (.sigma ⟨1, by omega⟩))) *
         .of .bondOne)

/-- The irredundant single-bond presentation of the tight bonded braid monoid on `n` strands. -/
abbrev IrredundantTightMonoid (n : ℕ) : Type := PresentedMonoid (IrredundantTightRel n)

/-- Elementary positive crossing `σ i` in `IrredundantTightMonoid n`. -/
def irredundantTightSigma {n : ℕ} (i : Fin (n - 1)) : IrredundantTightMonoid n :=
  PresentedMonoid.of (IrredundantTightRel n) (.sigma i)

/-- Elementary negative crossing `σ i⁻¹` in `IrredundantTightMonoid n`. -/
def irredundantTightSigmaInv {n : ℕ} (i : Fin (n - 1)) : IrredundantTightMonoid n :=
  PresentedMonoid.of (IrredundantTightRel n) (.sigmaInv i)

/-- The single tight bond generator `b_0` in `IrredundantTightMonoid n`. -/
def irredundantTightBondOne (n : ℕ) : IrredundantTightMonoid n :=
  PresentedMonoid.of (IrredundantTightRel n) .bondOne

/-- Unfolding equation for `irredundantTightSigma i`. -/
lemma irredundantTightSigma_def {n : ℕ} (i : Fin (n - 1)) :
    irredundantTightSigma i = PresentedMonoid.of (IrredundantTightRel n) (.sigma i) := (rfl)

/-- Unfolding equation for `irredundantTightSigmaInv i`. -/
lemma irredundantTightSigmaInv_def {n : ℕ} (i : Fin (n - 1)) :
    irredundantTightSigmaInv i = PresentedMonoid.of (IrredundantTightRel n) (.sigmaInv i) := (rfl)

/-- Unfolding equation for `irredundantTightBondOne n`. -/
lemma irredundantTightBondOne_def (n : ℕ) :
    irredundantTightBondOne n = PresentedMonoid.of (IrredundantTightRel n) .bondOne := (rfl)

/-- Right inverse relation `σ i * σ i⁻¹ = 1` in `IrredundantTightMonoid n`. -/
@[simp]
theorem irredundantTightSigma_mul_inv {n : ℕ} (i : Fin (n - 1)) :
    irredundantTightSigma i * irredundantTightSigmaInv i = 1 :=
  PresentedMonoid.mk_eq_mk_of_rel (.sigma_mul_inv i)

/-- Left inverse relation `σ i⁻¹ * σ i = 1` in `IrredundantTightMonoid n`. -/
@[simp]
theorem irredundantTightSigmaInv_mul {n : ℕ} (i : Fin (n - 1)) :
    irredundantTightSigmaInv i * irredundantTightSigma i = 1 :=
  PresentedMonoid.mk_eq_mk_of_rel (.inv_mul_sigma i)

/-- Distant Artin crossings commute in `IrredundantTightMonoid n`. -/
theorem irredundantTightSigma_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1) :
    irredundantTightSigma i * irredundantTightSigma j =
      irredundantTightSigma j * irredundantTightSigma i :=
  PresentedMonoid.mk_eq_mk_of_rel (.braid_comm h)

/-- Adjacent Artin crossings satisfy the braid relation in `IrredundantTightMonoid n`. -/
theorem irredundantTightSigma_braid {n : ℕ} (i : ℕ) (hi : i + 1 < n - 1) :
    irredundantTightSigma ⟨i, by omega⟩ * irredundantTightSigma ⟨i + 1, hi⟩ *
        irredundantTightSigma ⟨i, by omega⟩ =
      irredundantTightSigma ⟨i + 1, hi⟩ * irredundantTightSigma ⟨i, by omega⟩ *
        irredundantTightSigma ⟨i + 1, hi⟩ :=
  PresentedMonoid.mk_eq_mk_of_rel (.braid_adj i hi)

/-- Commutation of `b_0` with the conjugate representing `b_2` in `IrredundantTightMonoid n`. -/
theorem irredundantTightBondOne_comm_conj {n : ℕ} (hn : 4 ≤ n) :
    let s0 := irredundantTightSigma (n := n) ⟨0, by omega⟩
    let s1 := irredundantTightSigma (n := n) ⟨1, by omega⟩
    let s2 := irredundantTightSigma (n := n) ⟨2, by omega⟩
    let s0Inv := irredundantTightSigmaInv (n := n) ⟨0, by omega⟩
    let s1Inv := irredundantTightSigmaInv (n := n) ⟨1, by omega⟩
    let s2Inv := irredundantTightSigmaInv (n := n) ⟨2, by omega⟩
    let b := irredundantTightBondOne n
    let w := s1 * s0 * s2 * s1
    let wInv := s1Inv * s2Inv * s0Inv * s1Inv
    b * (wInv * b * w) = (wInv * b * w) * b :=
  PresentedMonoid.mk_eq_mk_of_rel (.bondOne_comm_conj hn)

/-- Commutation of `b_0` with positive crossings `σ j` for `2 ≤ j` in
`IrredundantTightMonoid n`. -/
theorem irredundantTightBondOne_sigma_comm {n : ℕ} (j : Fin (n - 1)) (hj : 2 ≤ j.1) :
    irredundantTightBondOne n * irredundantTightSigma j =
      irredundantTightSigma j * irredundantTightBondOne n :=
  PresentedMonoid.mk_eq_mk_of_rel (.bondOne_sigma_comm j hj)

/-- Commutation of `b_0` with `σ_0` in `IrredundantTightMonoid n`. -/
theorem irredundantTightBondOne_sigma_zero {n : ℕ} (hn : 2 ≤ n) :
    irredundantTightBondOne n * irredundantTightSigma ⟨0, by omega⟩ =
      irredundantTightSigma ⟨0, by omega⟩ * irredundantTightBondOne n :=
  PresentedMonoid.mk_eq_mk_of_rel (.bondOne_sigma_zero hn)

/-- Commutation of `b_0` with `(σ_1 * σ_0) * (σ_0 * σ_1)` in `IrredundantTightMonoid n`. -/
theorem irredundantTightBondOne_comm_conj_adj {n : ℕ} (hn : 3 ≤ n) :
    let s0 := irredundantTightSigma (n := n) ⟨0, by omega⟩
    let s1 := irredundantTightSigma (n := n) ⟨1, by omega⟩
    let b := irredundantTightBondOne n
    b * ((s1 * s0) * (s0 * s1)) = ((s1 * s0) * (s0 * s1)) * b :=
  PresentedMonoid.mk_eq_mk_of_rel (.bondOne_comm_conj_adj hn)

/-- Universal property of `IrredundantTightMonoid n`. -/
def irredundantTightLift {n : ℕ} {M : Type*} [Monoid M]
    (s sInv : Fin (n - 1) → M) (b0 : M)
    (hmul : ∀ i, s i * sInv i = 1)
    (hinv : ∀ i, sInv i * s i = 1)
    (hbraid_comm : ∀ {i j : Fin (n - 1)},
      i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1 → s i * s j = s j * s i)
    (hbraid_adj : ∀ (i : ℕ) (hi : i + 1 < n - 1),
      s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ =
        s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩)
    (hconj : ∀ (hn : 4 ≤ n),
      let w := s ⟨1, by omega⟩ * s ⟨0, by omega⟩ * s ⟨2, by omega⟩ * s ⟨1, by omega⟩
      let wInv := sInv ⟨1, by omega⟩ * sInv ⟨2, by omega⟩ * sInv ⟨0, by omega⟩ *
        sInv ⟨1, by omega⟩
      b0 * (wInv * b0 * w) = (wInv * b0 * w) * b0)
    (hs_comm : ∀ (j : Fin (n - 1)), 2 ≤ j.1 → b0 * s j = s j * b0)
    (hs0 : ∀ (hn : 2 ≤ n), b0 * s ⟨0, by omega⟩ = s ⟨0, by omega⟩ * b0)
    (hadj : ∀ (hn : 3 ≤ n),
      b0 * ((s ⟨1, by omega⟩ * s ⟨0, by omega⟩) * (s ⟨0, by omega⟩ * s ⟨1, by omega⟩)) =
        ((s ⟨1, by omega⟩ * s ⟨0, by omega⟩) * (s ⟨0, by omega⟩ * s ⟨1, by omega⟩)) * b0) :
    IrredundantTightMonoid n →* M :=
  PresentedMonoid.lift (fun g ↦ match g with
    | .sigma i => s i
    | .sigmaInv i => sInv i
    | .bondOne => b0) <| by
    intro x y hrel
    cases hrel with
    | sigma_mul_inv i => simp [hmul i]
    | inv_mul_sigma i => simp [hinv i]
    | braid_comm h => simp [hbraid_comm h]
    | braid_adj i hi => simp [hbraid_adj i hi]
    | bondOne_comm_conj hn => simp [hconj hn]
    | bondOne_sigma_comm j hj => simp [hs_comm j hj]
    | bondOne_sigma_zero hn => simp [hs0 hn]
    | bondOne_comm_conj_adj hn => simp [hadj hn]

/-- Evaluation of `irredundantTightLift` on `irredundantTightSigma i`. -/
@[simp]
theorem irredundantTightLift_sigma {n : ℕ} {M : Type*} [Monoid M]
    (s sInv : Fin (n - 1) → M) (b0 : M)
    (hmul hinv hbraid_comm hbraid_adj hconj hs_comm hs0 hadj) (i : Fin (n - 1)) :
    irredundantTightLift s sInv b0 hmul hinv hbraid_comm hbraid_adj hconj hs_comm hs0 hadj
      (irredundantTightSigma i) = s i := by
  rw [irredundantTightLift, irredundantTightSigma_def, PresentedMonoid.lift_of]

/-- Evaluation of `irredundantTightLift` on `irredundantTightSigmaInv i`. -/
@[simp]
theorem irredundantTightLift_sigmaInv {n : ℕ} {M : Type*} [Monoid M]
    (s sInv : Fin (n - 1) → M) (b0 : M)
    (hmul hinv hbraid_comm hbraid_adj hconj hs_comm hs0 hadj) (i : Fin (n - 1)) :
    irredundantTightLift s sInv b0 hmul hinv hbraid_comm hbraid_adj hconj hs_comm hs0 hadj
      (irredundantTightSigmaInv i) = sInv i := by
  rw [irredundantTightLift, irredundantTightSigmaInv_def, PresentedMonoid.lift_of]

/-- Evaluation of `irredundantTightLift` on `irredundantTightBondOne n`. -/
@[simp]
theorem irredundantTightLift_bondOne {n : ℕ} {M : Type*} [Monoid M]
    (s sInv : Fin (n - 1) → M) (b0 : M)
    (hmul hinv hbraid_comm hbraid_adj hconj hs_comm hs0 hadj) :
    irredundantTightLift s sInv b0 hmul hinv hbraid_comm hbraid_adj hconj hs_comm hs0 hadj
      (irredundantTightBondOne n) = b0 := by
  rw [irredundantTightLift, irredundantTightBondOne_def, PresentedMonoid.lift_of]

/-- Extensionality for monoid homomorphisms out of `IrredundantTightMonoid n`. -/
@[ext]
theorem irredundantTightHom_ext {n : ℕ} {M : Type*} [Monoid M]
    {φ ψ : IrredundantTightMonoid n →* M}
    (hs : ∀ i, φ (irredundantTightSigma i) = ψ (irredundantTightSigma i))
    (hsInv : ∀ i, φ (irredundantTightSigmaInv i) = ψ (irredundantTightSigmaInv i))
    (hb : φ (irredundantTightBondOne n) = ψ (irredundantTightBondOne n)) :
    φ = ψ := by
  apply PresentedMonoid.ext
  rintro (i | i | _)
  · exact hs i
  · exact hsInv i
  · exact hb

/-- Canonical monoid homomorphism from `BraidGroup n` into `IrredundantTightMonoid n`. -/
def ofBraidToIrredundantTight (n : ℕ) : BraidGroup n →* IrredundantTightMonoid n :=
  braidHomOfUnits irredundantTightSigma irredundantTightSigmaInv
    irredundantTightSigma_mul_inv irredundantTightSigmaInv_mul
    irredundantTightSigma_comm irredundantTightSigma_braid

/-- Evaluation of `ofBraidToIrredundantTight` on `sigma i`. -/
@[simp]
theorem ofBraidToIrredundantTight_sigma {n : ℕ} (i : Fin (n - 1)) :
    ofBraidToIrredundantTight n (sigma i) = irredundantTightSigma i := by
  rw [ofBraidToIrredundantTight]
  exact braidHomOfUnits_sigma ..

/-- Evaluation of `ofBraidToIrredundantTight` on `(sigma i)⁻¹`. -/
@[simp]
theorem ofBraidToIrredundantTight_sigma_inv {n : ℕ} (i : Fin (n - 1)) :
    ofBraidToIrredundantTight n (sigma i)⁻¹ = irredundantTightSigmaInv i := by
  rw [ofBraidToIrredundantTight]
  exact braidHomOfUnits_sigma_inv ..

section IrredundantTightEquiv

/-- In `IrredundantTightMonoid n` (`2 ≤ n`), the `k`-th tight bond reconstructed by conjugating
`b_0` by `tightShiftWord n hn k`. -/
private def shiftedBond {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : IrredundantTightMonoid n :=
  ofBraidToIrredundantTight n (tightShiftWord n hn k)⁻¹ *
    irredundantTightBondOne n *
    ofBraidToIrredundantTight n (tightShiftWord n hn k)

private lemma shiftedBond_zero {n : ℕ} (hn : 2 ≤ n) :
    shiftedBond hn 0 = irredundantTightBondOne n := by
  simp [shiftedBond]

private lemma shiftedBond_succ {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk : k + 1 < n - 1) :
    shiftedBond hn (k + 1) =
      ofBraidToIrredundantTight n (sigma ⟨k + 1, hk⟩ * sigma ⟨k, by omega⟩)⁻¹ *
        shiftedBond hn k *
        ofBraidToIrredundantTight n (sigma ⟨k + 1, hk⟩ * sigma ⟨k, by omega⟩) := by
  simp only [shiftedBond, tightShiftWord_succ_of_lt hn hk, mul_inv_rev, map_mul, mul_assoc]

private lemma shiftedBond_two {n : ℕ} (hn : 4 ≤ n) :
    shiftedBond (n := n) (by omega) 2 =
      irredundantTightSigmaInv ⟨1, by omega⟩ * irredundantTightSigmaInv ⟨2, by omega⟩ *
        irredundantTightSigmaInv ⟨0, by omega⟩ * irredundantTightSigmaInv ⟨1, by omega⟩ *
        irredundantTightBondOne n *
        (irredundantTightSigma ⟨1, by omega⟩ * irredundantTightSigma ⟨0, by omega⟩ *
          irredundantTightSigma ⟨2, by omega⟩ * irredundantTightSigma ⟨1, by omega⟩) := by
  have h1 : 0 + 1 < n - 1 := by omega
  have h2 : 1 + 1 < n - 1 := by omega
  rw [shiftedBond_succ (by omega) h2, shiftedBond_succ (by omega) h1, shiftedBond_zero]
  simp only [mul_inv_rev, map_mul, ofBraidToIrredundantTight_sigma,
    ofBraidToIrredundantTight_sigma_inv, mul_assoc]

private lemma conj_mul_irred {n : ℕ} (b : BraidGroup n) (x y : IrredundantTightMonoid n) :
    ofBraidToIrredundantTight n b⁻¹ * (x * y) * ofBraidToIrredundantTight n b =
      (ofBraidToIrredundantTight n b⁻¹ * x * ofBraidToIrredundantTight n b) *
        (ofBraidToIrredundantTight n b⁻¹ * y * ofBraidToIrredundantTight n b) := by
  have h1 : ofBraidToIrredundantTight n b * ofBraidToIrredundantTight n b⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  calc ofBraidToIrredundantTight n b⁻¹ * (x * y) * ofBraidToIrredundantTight n b
      = ofBraidToIrredundantTight n b⁻¹ * x * 1 * y * ofBraidToIrredundantTight n b := by
          simp only [mul_one, mul_assoc]
    _ = ofBraidToIrredundantTight n b⁻¹ * x *
          (ofBraidToIrredundantTight n b * ofBraidToIrredundantTight n b⁻¹) * y *
          ofBraidToIrredundantTight n b := by rw [h1]
    _ = (ofBraidToIrredundantTight n b⁻¹ * x * ofBraidToIrredundantTight n b) *
          (ofBraidToIrredundantTight n b⁻¹ * y * ofBraidToIrredundantTight n b) := by
          simp only [mul_assoc]

private lemma conj_eq_of_commute_irred {n : ℕ} {x : IrredundantTightMonoid n} (b : BraidGroup n)
    (hxb : Commute x (ofBraidToIrredundantTight n b)) :
    ofBraidToIrredundantTight n b⁻¹ * x * ofBraidToIrredundantTight n b = x := by
  have h1 : ofBraidToIrredundantTight n b⁻¹ * ofBraidToIrredundantTight n b = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  rw [mul_assoc, hxb.eq, ← mul_assoc, h1, one_mul]

private lemma commute_conj_of_commute {n : ℕ} {x y : IrredundantTightMonoid n}
    (b : BraidGroup n) (hxy : Commute x y) :
    Commute (ofBraidToIrredundantTight n b⁻¹ * x * ofBraidToIrredundantTight n b)
      (ofBraidToIrredundantTight n b⁻¹ * y * ofBraidToIrredundantTight n b) := by
  change (ofBraidToIrredundantTight n b⁻¹ * x * ofBraidToIrredundantTight n b) *
      (ofBraidToIrredundantTight n b⁻¹ * y * ofBraidToIrredundantTight n b) =
    (ofBraidToIrredundantTight n b⁻¹ * y * ofBraidToIrredundantTight n b) *
      (ofBraidToIrredundantTight n b⁻¹ * x * ofBraidToIrredundantTight n b)
  rw [← conj_mul_irred b x y, ← conj_mul_irred b y x, hxy.eq]

private lemma shiftedBond_adj_left {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk : k + 1 < n - 1) :
    shiftedBond hn k * irredundantTightSigma ⟨k + 1, hk⟩ * irredundantTightSigma ⟨k, by omega⟩ =
      irredundantTightSigma ⟨k + 1, hk⟩ * irredundantTightSigma ⟨k, by omega⟩ *
        shiftedBond hn (k + 1) := by
  let ι := ofBraidToIrredundantTight n
  let step : BraidGroup n := sigma ⟨k + 1, hk⟩ * sigma ⟨k, by omega⟩
  have hstep : ι step =
      irredundantTightSigma ⟨k + 1, hk⟩ * irredundantTightSigma ⟨k, by omega⟩ := by
    simp [ι, step]
  have hmul : ι step * ι step⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rw [shiftedBond_succ hn hk]
  calc shiftedBond hn k * irredundantTightSigma ⟨k + 1, hk⟩ * irredundantTightSigma ⟨k, by omega⟩
      = shiftedBond hn k * ι step := by rw [hstep, mul_assoc]
    _ = (ι step * ι step⁻¹) * shiftedBond hn k * ι step := by rw [hmul, one_mul]
    _ = irredundantTightSigma ⟨k + 1, hk⟩ * irredundantTightSigma ⟨k, by omega⟩ *
          (ι step⁻¹ * shiftedBond hn k * ι step) := by rw [hstep]; simp only [mul_assoc]

private lemma shiftedBond_sigma_self {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    shiftedBond hn i.1 * irredundantTightSigma i =
      irredundantTightSigma i * shiftedBond hn i.1 := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero =>
    rw [shiftedBond_zero]
    exact irredundantTightBondOne_sigma_zero hn
  | succ k ih =>
    have hk' : k < n - 1 := by omega
    have hcomm : Commute (shiftedBond hn k) (irredundantTightSigma ⟨k, hk'⟩) := ih hk'
    have hconj := commute_conj_of_commute (sigma ⟨k + 1, hk⟩ * sigma ⟨k, hk'⟩) hcomm
    have hsig :
        ofBraidToIrredundantTight n (sigma ⟨k + 1, hk⟩ * sigma ⟨k, hk'⟩)⁻¹ *
            irredundantTightSigma ⟨k, hk'⟩ *
            ofBraidToIrredundantTight n (sigma ⟨k + 1, hk⟩ * sigma ⟨k, hk'⟩) =
          irredundantTightSigma ⟨k + 1, hk⟩ := by
      rw [← ofBraidToIrredundantTight_sigma ⟨k, hk'⟩, ← map_mul, ← map_mul,
        braid_conj_step_sigma k hk, ofBraidToIrredundantTight_sigma]
    rw [← shiftedBond_succ hn hk, hsig] at hconj
    exact hconj.eq

private lemma shiftedBond_sigma_comm {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk : k < n - 1)
    {j : Fin (n - 1)} (h : k + 2 ≤ j.1 ∨ j.1 + 2 ≤ k) :
    shiftedBond hn k * irredundantTightSigma j =
      irredundantTightSigma j * shiftedBond hn k := by
  rcases h with hlt | hgt
  · have hbj : Commute (irredundantTightBondOne n) (irredundantTightSigma j) :=
      irredundantTightBondOne_sigma_comm j (by omega)
    have hcw : Commute (ofBraidToIrredundantTight n (tightShiftWord n hn k))
        (irredundantTightSigma j) := by
      rw [← ofBraidToIrredundantTight_sigma j]
      exact (commute_tightShiftWord_sigma hn hlt).map _
    have hcwinv : Commute (ofBraidToIrredundantTight n (tightShiftWord n hn k)⁻¹)
        (irredundantTightSigma j) := by
      rw [← ofBraidToIrredundantTight_sigma j]
      exact ((commute_tightShiftWord_sigma hn hlt).inv_left).map _
    exact ((hcwinv.mul_left hbj).mul_left hcw).eq
  · have hj2 : j.1 + 2 < n - 1 := by omega
    let w := tightShiftWord n hn k
    have hws : w * sigma ⟨j.1, j.isLt⟩ = sigma ⟨j.1 + 2, hj2⟩ * w :=
      tightShiftWord_mul_sigma_eq_of_le hn hgt hk
    have hsig :
        ofBraidToIrredundantTight n w⁻¹ * irredundantTightSigma ⟨j.1 + 2, hj2⟩ *
            ofBraidToIrredundantTight n w =
          irredundantTightSigma j := by
      have h1 : ofBraidToIrredundantTight n w⁻¹ * ofBraidToIrredundantTight n w = 1 := by
        rw [← map_mul, inv_mul_cancel, map_one]
      have hws' : ofBraidToIrredundantTight n w * irredundantTightSigma j =
          irredundantTightSigma ⟨j.1 + 2, hj2⟩ * ofBraidToIrredundantTight n w := by
        simpa [← ofBraidToIrredundantTight_sigma] using congrArg (ofBraidToIrredundantTight n) hws
      calc ofBraidToIrredundantTight n w⁻¹ * irredundantTightSigma ⟨j.1 + 2, hj2⟩ *
              ofBraidToIrredundantTight n w
          = ofBraidToIrredundantTight n w⁻¹ *
              (irredundantTightSigma ⟨j.1 + 2, hj2⟩ * ofBraidToIrredundantTight n w) := by
                simp only [mul_assoc]
        _ = ofBraidToIrredundantTight n w⁻¹ *
              (ofBraidToIrredundantTight n w * irredundantTightSigma j) := by rw [hws']
        _ = (ofBraidToIrredundantTight n w⁻¹ * ofBraidToIrredundantTight n w) *
              irredundantTightSigma j := by simp only [mul_assoc]
        _ = irredundantTightSigma j := by rw [h1, one_mul]
    have hcomm2 : Commute (irredundantTightBondOne n)
        (irredundantTightSigma (n := n) ⟨j.1 + 2, hj2⟩) :=
      irredundantTightBondOne_sigma_comm ⟨j.1 + 2, hj2⟩ (by simp)
    have hconj := commute_conj_of_commute w hcomm2
    rw [hsig] at hconj
    exact hconj.eq

private lemma shiftedBond_adj_right {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (hk : k + 1 < n - 1) :
    irredundantTightSigma ⟨k, by omega⟩ * irredundantTightSigma ⟨k + 1, hk⟩ * shiftedBond hn k =
      shiftedBond hn (k + 1) * irredundantTightSigma ⟨k, by omega⟩ *
        irredundantTightSigma ⟨k + 1, hk⟩ := by
  induction k with
  | zero =>
    have h3 : 3 ≤ n := by omega
    have hrel :
        irredundantTightBondOne n *
            (irredundantTightSigma ⟨1, hk⟩ * irredundantTightSigma ⟨0, by omega⟩ *
              (irredundantTightSigma ⟨0, by omega⟩ * irredundantTightSigma ⟨1, hk⟩)) =
          irredundantTightSigma ⟨1, hk⟩ * irredundantTightSigma ⟨0, by omega⟩ *
            (irredundantTightSigma ⟨0, by omega⟩ * irredundantTightSigma ⟨1, hk⟩) *
            irredundantTightBondOne n :=
      irredundantTightBondOne_comm_conj_adj h3
    let step : BraidGroup n := sigma ⟨1, hk⟩ * sigma ⟨0, by omega⟩
    have hstep : ofBraidToIrredundantTight n step =
        irredundantTightSigma ⟨1, hk⟩ * irredundantTightSigma ⟨0, by omega⟩ := by
      simp [step]
    have hstep_inv : ofBraidToIrredundantTight n step⁻¹ *
        (irredundantTightSigma ⟨1, hk⟩ * irredundantTightSigma ⟨0, by omega⟩) = 1 := by
      rw [← hstep, ← map_mul, inv_mul_cancel, map_one]
    rw [shiftedBond_zero, shiftedBond_succ hn hk, shiftedBond_zero]
    calc irredundantTightSigma ⟨0, by omega⟩ * irredundantTightSigma ⟨1, hk⟩ *
            irredundantTightBondOne n
        = (ofBraidToIrredundantTight n step⁻¹ *
            (irredundantTightSigma ⟨1, hk⟩ * irredundantTightSigma ⟨0, by omega⟩)) *
            (irredundantTightSigma ⟨0, by omega⟩ * irredundantTightSigma ⟨1, hk⟩ *
              irredundantTightBondOne n) := by rw [hstep_inv, one_mul]
      _ = ofBraidToIrredundantTight n step⁻¹ *
            (irredundantTightSigma ⟨1, hk⟩ * irredundantTightSigma ⟨0, by omega⟩ *
              (irredundantTightSigma ⟨0, by omega⟩ * irredundantTightSigma ⟨1, hk⟩) *
              irredundantTightBondOne n) := by simp only [mul_assoc]
      _ = ofBraidToIrredundantTight n step⁻¹ *
            (irredundantTightBondOne n *
              (irredundantTightSigma ⟨1, hk⟩ * irredundantTightSigma ⟨0, by omega⟩ *
                (irredundantTightSigma ⟨0, by omega⟩ * irredundantTightSigma ⟨1, hk⟩))) := by
            rw [← hrel]
      _ = (ofBraidToIrredundantTight n step⁻¹ * irredundantTightBondOne n *
              ofBraidToIrredundantTight n step) *
            irredundantTightSigma ⟨0, by omega⟩ * irredundantTightSigma ⟨1, hk⟩ := by
            rw [hstep]; simp only [mul_assoc]
  | succ k ih =>
    have hk' : k + 1 < n - 1 := by omega
    have hih := ih hk'
    let d : BraidGroup n := sigma ⟨k + 2, hk⟩ * sigma ⟨k + 1, hk'⟩ * sigma ⟨k, by omega⟩
    let ι := ofBraidToIrredundantTight n
    have hd_s0 : ι d⁻¹ * irredundantTightSigma ⟨k, by omega⟩ * ι d =
        irredundantTightSigma ⟨k + 1, hk'⟩ := by
      rw [← ofBraidToIrredundantTight_sigma ⟨k, by omega⟩, ← map_mul, ← map_mul,
        braid_conj_three_first k hk, ofBraidToIrredundantTight_sigma]
    have hd_s1 : ι d⁻¹ * irredundantTightSigma ⟨k + 1, hk'⟩ * ι d =
        irredundantTightSigma ⟨k + 2, hk⟩ := by
      rw [← ofBraidToIrredundantTight_sigma ⟨k + 1, hk'⟩, ← map_mul, ← map_mul,
        braid_conj_three_second k hk, ofBraidToIrredundantTight_sigma]
    have hd_b0 : ι d⁻¹ * shiftedBond hn k * ι d = shiftedBond hn (k + 1) := by
      let s2 : BraidGroup n := sigma ⟨k + 2, hk⟩
      let st : BraidGroup n := sigma ⟨k + 1, hk'⟩ * sigma ⟨k, by omega⟩
      have hd_eq : d = s2 * st := by simp [d, s2, st, mul_assoc]
      have hcomm : Commute (shiftedBond hn k) (ι s2) := by
        change shiftedBond hn k * ι s2 = ι s2 * shiftedBond hn k
        simpa [ι, s2] using shiftedBond_sigma_comm hn (by omega) (Or.inl (by simp))
      rw [hd_eq, mul_inv_rev, map_mul, map_mul]
      calc ι st⁻¹ * ι s2⁻¹ * shiftedBond hn k * (ι s2 * ι st)
          = ι st⁻¹ * (ι s2⁻¹ * shiftedBond hn k * ι s2) * ι st := by simp only [mul_assoc]
        _ = ι st⁻¹ * shiftedBond hn k * ι st := by rw [conj_eq_of_commute_irred s2 hcomm]
        _ = shiftedBond hn (k + 1) := (shiftedBond_succ hn hk').symm
    have hd_b1 : ι d⁻¹ * shiftedBond hn (k + 1) * ι d = shiftedBond hn (k + 2) := by
      let s0 : BraidGroup n := sigma ⟨k, by omega⟩
      let st : BraidGroup n := sigma ⟨k + 2, hk⟩ * sigma ⟨k + 1, hk'⟩
      have hd_eq : d = st * s0 := rfl
      have hcomm : Commute (shiftedBond hn (k + 2)) (ι s0) := by
        change shiftedBond hn (k + 2) * ι s0 = ι s0 * shiftedBond hn (k + 2)
        simpa [ι, s0] using shiftedBond_sigma_comm hn hk (Or.inr (by simp))
      rw [hd_eq, mul_inv_rev, map_mul, map_mul]
      calc ι s0⁻¹ * ι st⁻¹ * shiftedBond hn (k + 1) * (ι st * ι s0)
          = ι s0⁻¹ * (ι st⁻¹ * shiftedBond hn (k + 1) * ι st) * ι s0 := by simp only [mul_assoc]
        _ = ι s0⁻¹ * shiftedBond hn (k + 2) * ι s0 := by rw [← shiftedBond_succ hn hk]
        _ = shiftedBond hn (k + 2) := conj_eq_of_commute_irred s0 hcomm
    have hleft :
        ι d⁻¹ * (irredundantTightSigma ⟨k, by omega⟩ * irredundantTightSigma ⟨k + 1, hk'⟩ *
            shiftedBond hn k) * ι d =
          irredundantTightSigma ⟨k + 1, hk'⟩ * irredundantTightSigma ⟨k + 2, hk⟩ *
            shiftedBond hn (k + 1) := by
      rw [conj_mul_irred, conj_mul_irred, hd_s0, hd_s1, hd_b0]
    have hright :
        ι d⁻¹ * (shiftedBond hn (k + 1) * irredundantTightSigma ⟨k, by omega⟩ *
            irredundantTightSigma ⟨k + 1, hk'⟩) * ι d =
          shiftedBond hn (k + 2) * irredundantTightSigma ⟨k + 1, hk'⟩ *
            irredundantTightSigma ⟨k + 2, hk⟩ := by
      rw [conj_mul_irred, conj_mul_irred, hd_b1, hd_s0, hd_s1]
    have hconj_eq := congrArg (fun x ↦ ι d⁻¹ * x * ι d) hih
    exact hleft.symm.trans (hconj_eq.trans hright)

private lemma shiftedBond_comm_add_two {n : ℕ} (hn : 2 ≤ n) (i : ℕ) (hi : i + 2 < n - 1) :
    Commute (shiftedBond hn i) (shiftedBond hn (i + 2)) := by
  induction i with
  | zero =>
    have h4 : 4 ≤ n := by omega
    rw [shiftedBond_zero, shiftedBond_two h4]
    exact irredundantTightBondOne_comm_conj h4
  | succ i ih =>
    have hi' : i + 2 < n - 1 := by omega
    have hih := ih hi'
    let ι := ofBraidToIrredundantTight n
    let step1 : BraidGroup n := sigma ⟨i + 3, hi⟩ * sigma ⟨i + 2, hi'⟩
    let step0 : BraidGroup n := sigma ⟨i + 1, by omega⟩ * sigma ⟨i, by omega⟩
    let e : BraidGroup n := step1 * step0
    have h_step1_bi : Commute (shiftedBond hn i) (ι step1) := by
      rw [show ι step1 = irredundantTightSigma ⟨i + 3, hi⟩ * irredundantTightSigma ⟨i + 2, hi'⟩
        by simp [ι, step1]]
      exact Commute.mul_right (shiftedBond_sigma_comm hn (by omega) (Or.inl (by simp)))
        (shiftedBond_sigma_comm hn (by omega) (Or.inl (by simp)))
    have h_bi : ι e⁻¹ * shiftedBond hn i * ι e = shiftedBond hn (i + 1) := by
      rw [show e = step1 * step0 from rfl, mul_inv_rev, map_mul, map_mul]
      calc ι step0⁻¹ * ι step1⁻¹ * shiftedBond hn i * (ι step1 * ι step0)
          = ι step0⁻¹ * (ι step1⁻¹ * shiftedBond hn i * ι step1) * ι step0 := by
              simp only [mul_assoc]
        _ = ι step0⁻¹ * shiftedBond hn i * ι step0 := by
              rw [conj_eq_of_commute_irred step1 h_step1_bi]
        _ = shiftedBond hn (i + 1) := (shiftedBond_succ hn (by omega)).symm
    have h_step0_b3 : Commute (shiftedBond hn (i + 3)) (ι step0) := by
      rw [show ι step0 =
          irredundantTightSigma ⟨i + 1, by omega⟩ * irredundantTightSigma ⟨i, by omega⟩
        by simp [ι, step0]]
      exact Commute.mul_right (shiftedBond_sigma_comm hn hi (Or.inr (by simp)))
        (shiftedBond_sigma_comm hn hi (Or.inr (by simp)))
    have h_bi2 : ι e⁻¹ * shiftedBond hn (i + 2) * ι e = shiftedBond hn (i + 3) := by
      rw [show e = step1 * step0 from rfl, mul_inv_rev, map_mul, map_mul]
      calc ι step0⁻¹ * ι step1⁻¹ * shiftedBond hn (i + 2) * (ι step1 * ι step0)
          = ι step0⁻¹ * (ι step1⁻¹ * shiftedBond hn (i + 2) * ι step1) * ι step0 := by
              simp only [mul_assoc]
        _ = ι step0⁻¹ * shiftedBond hn (i + 3) * ι step0 := by
              rw [← shiftedBond_succ hn hi]
        _ = shiftedBond hn (i + 3) := conj_eq_of_commute_irred step0 h_step0_b3
    have hconj := commute_conj_of_commute e hih
    rw [h_bi, h_bi2] at hconj
    exact hconj

private lemma shiftedBond_comm {n : ℕ} (hn : 2 ≤ n) {i j : Fin (n - 1)}
    (h : i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1) :
    shiftedBond hn i.1 * shiftedBond hn j.1 = shiftedBond hn j.1 * shiftedBond hn i.1 := by
  suffices hfwd : ∀ {a b : ℕ}, b < n - 1 → a + 2 ≤ b →
      Commute (shiftedBond hn a) (shiftedBond hn b) by
    rcases h with hij | hji
    · exact (hfwd j.isLt hij).eq
    · exact (hfwd i.isLt hji).symm.eq
  intro a b hb hab
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  induction d generalizing b with
  | zero =>
    obtain rfl : b = a + 2 := by omega
    exact shiftedBond_comm_add_two hn a hb
  | succ d ih =>
    have hih := ih (b := a + 2 + d) (by omega) (by omega) rfl
    have hkb : a + 2 + d + 1 < n - 1 := by omega
    obtain rfl : b = a + 2 + d + 1 := by omega
    let ι := ofBraidToIrredundantTight n
    let step : BraidGroup n := sigma ⟨a + 2 + d + 1, hkb⟩ * sigma ⟨a + 2 + d, by omega⟩
    have hstep : Commute (shiftedBond hn a) (ι step) := by
      rw [show ι step = irredundantTightSigma ⟨a + 2 + d + 1, hkb⟩ *
          irredundantTightSigma ⟨a + 2 + d, by omega⟩ by simp [ι, step]]
      exact Commute.mul_right (shiftedBond_sigma_comm hn (by omega) (Or.inl (by dsimp; omega)))
        (shiftedBond_sigma_comm hn (by omega) (Or.inl (by dsimp; omega)))
    have hstepInv : Commute (shiftedBond hn a) (ι step⁻¹) :=
      commute_inv_of_commute hstep.eq (by rw [← map_mul, mul_inv_cancel, map_one])
        (by rw [← map_mul, inv_mul_cancel, map_one])
    rw [shiftedBond_succ hn hkb]
    exact (hstepInv.mul_right hih).mul_right hstep

/-- For `2 ≤ n`, the irredundant single-bond presentation `IrredundantTightMonoid n` is
isomorphic to `TightBondedBraidMonoid n`. -/
def irredundantTightEquiv {n : ℕ} (hn : 2 ≤ n) :
    IrredundantTightMonoid n ≃* TightBondedBraidMonoid n :=
  let toFun : IrredundantTightMonoid n →* TightBondedBraidMonoid n :=
    irredundantTightLift tightSigma tightSigmaInv (tightBond ⟨0, by omega⟩)
      tightSigma_mul_tightSigmaInv tightSigmaInv_mul_tightSigma
      tightSigma_comm tightSigma_braid
      (fun hn4 ↦ by
        have hb2 : tightBond ⟨2, by omega⟩ =
            ofBraidToTight n (tightShiftWord n (by omega) 2)⁻¹ *
              tightBond ⟨0, by omega⟩ *
              ofBraidToTight n (tightShiftWord n (by omega) 2) :=
          tightBond_eq_conj_tightShiftWord (n := n) (by omega) ⟨2, by omega⟩
        have hw :
            ofBraidToTight n (tightShiftWord n (by omega) 2) =
              tightSigma ⟨1, by omega⟩ * tightSigma ⟨0, by omega⟩ *
                tightSigma ⟨2, by omega⟩ * tightSigma ⟨1, by omega⟩ := by
          have h1 : 0 + 1 < n - 1 := by omega
          have h2 : 1 + 1 < n - 1 := by omega
          rw [tightShiftWord_succ_of_lt (by omega) h2,
            tightShiftWord_succ_of_lt (by omega) h1, tightShiftWord_zero, one_mul]
          simp only [map_mul, ofBraidToTight_sigma, mul_assoc]
        have hwInv :
            ofBraidToTight n (tightShiftWord n (by omega) 2)⁻¹ =
              tightSigmaInv ⟨1, by omega⟩ * tightSigmaInv ⟨2, by omega⟩ *
                tightSigmaInv ⟨0, by omega⟩ * tightSigmaInv ⟨1, by omega⟩ := by
          have h1 : 0 + 1 < n - 1 := by omega
          have h2 : 1 + 1 < n - 1 := by omega
          rw [tightShiftWord_succ_of_lt (by omega) h2,
            tightShiftWord_succ_of_lt (by omega) h1, tightShiftWord_zero, one_mul]
          simp only [mul_inv_rev, map_mul, ofBraidToTight_sigma_inv, mul_assoc]
        have hcomm := tightBond_comm (n := n) (i := ⟨0, by omega⟩) (j := ⟨2, by omega⟩)
          (Or.inl (by simp))
        rw [hb2, hw, hwInv] at hcomm
        simpa only [mul_assoc] using hcomm)
      (fun j hj ↦ tightBond_tightSigma_comm (Or.inl (by simp; omega)))
      (fun _ ↦ tightBond_tightSigma_self ⟨0, by omega⟩)
      (fun hn3 ↦ by
        have h1 : 0 + 1 < n - 1 := by omega
        have hl := tightBond_adj_left (n := n) 0 h1
        have hr := tightBond_adj_right (n := n) 0 h1
        calc tightBond (n := n) ⟨0, by omega⟩ *
                ((tightSigma (n := n) ⟨1, by omega⟩ * tightSigma (n := n) ⟨0, by omega⟩) *
                  (tightSigma (n := n) ⟨0, by omega⟩ * tightSigma (n := n) ⟨1, by omega⟩))
            = (tightBond ⟨0, by omega⟩ * tightSigma ⟨1, by omega⟩ *
                tightSigma ⟨0, by omega⟩) *
                (tightSigma ⟨0, by omega⟩ * tightSigma ⟨1, by omega⟩) := by
                  simp only [mul_assoc]
          _ = tightSigma ⟨1, by omega⟩ * tightSigma ⟨0, by omega⟩ *
                (tightBond ⟨1, by omega⟩ * tightSigma ⟨0, by omega⟩ *
                  tightSigma ⟨1, by omega⟩) := by rw [hl]; simp only [mul_assoc]
          _ = ((tightSigma ⟨1, by omega⟩ * tightSigma ⟨0, by omega⟩) *
                (tightSigma ⟨0, by omega⟩ * tightSigma ⟨1, by omega⟩)) *
                tightBond ⟨0, by omega⟩ := by rw [← hr]; simp only [mul_assoc])
  let invFun : TightBondedBraidMonoid n →* IrredundantTightMonoid n :=
    tightBondedLift irredundantTightSigma irredundantTightSigmaInv (fun i ↦ shiftedBond hn i.1)
      irredundantTightSigma_mul_inv irredundantTightSigmaInv_mul
      irredundantTightSigma_comm irredundantTightSigma_braid
      (shiftedBond_comm hn)
      (fun {i j} h ↦ shiftedBond_sigma_comm hn i.isLt h)
      (fun {i j} h ↦ commute_inv_of_commute (shiftedBond_sigma_comm hn i.isLt h)
        (irredundantTightSigma_mul_inv j) (irredundantTightSigmaInv_mul j))
      (shiftedBond_sigma_self hn)
      (fun i ↦ commute_inv_of_commute (shiftedBond_sigma_self hn i)
        (irredundantTightSigma_mul_inv i) (irredundantTightSigmaInv_mul i))
      (fun i hi ↦ shiftedBond_adj_left hn hi)
      (fun i hi ↦ shiftedBond_adj_right hn i hi)
  { toFun := toFun
    invFun := invFun
    left_inv := by
      intro x
      change invFun.comp toFun x = MonoidHom.id (IrredundantTightMonoid n) x
      refine DFunLike.congr_fun ?_ x
      exact irredundantTightHom_ext (fun i ↦ by simp [toFun, invFun])
        (fun i ↦ by simp [toFun, invFun])
        (by simp [toFun, invFun, shiftedBond_zero])
    right_inv := by
      intro x
      change toFun.comp invFun x = MonoidHom.id (TightBondedBraidMonoid n) x
      refine DFunLike.congr_fun ?_ x
      have hbraid : toFun.comp (ofBraidToIrredundantTight n) = ofBraidToTight n :=
        braidMonoidHom_ext fun i ↦ by simp [toFun]
      refine tightBondedHom_ext (fun i ↦ by simp [toFun, invFun])
        (fun i ↦ by simp [toFun, invFun]) (fun i ↦ ?_)
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
      have hinv_b : invFun (tightBond i) = shiftedBond hn i.1 := by simp [invFun]
      rw [hinv_b, shiftedBond, map_mul, map_mul]
      have h1 := DFunLike.congr_fun hbraid (tightShiftWord n hn i.1)⁻¹
      have h2 := DFunLike.congr_fun hbraid (tightShiftWord n hn i.1)
      simp only [MonoidHom.comp_apply] at h1 h2
      rw [h1, h2]
      have h0 : toFun (irredundantTightBondOne n) = tightBond ⟨0, by omega⟩ := by simp [toFun]
      rw [h0, ← tightBond_eq_conj_tightShiftWord hn i]
    map_mul' := fun x y ↦ toFun.map_mul x y }

/-- Forward evaluation of `irredundantTightEquiv` on `irredundantTightSigma i`. -/
@[simp]
theorem irredundantTightEquiv_sigma {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    irredundantTightEquiv hn (irredundantTightSigma i) = tightSigma i := by
  simp [irredundantTightEquiv]

/-- Forward evaluation of `irredundantTightEquiv` on `irredundantTightSigmaInv i`. -/
@[simp]
theorem irredundantTightEquiv_sigmaInv {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    irredundantTightEquiv hn (irredundantTightSigmaInv i) = tightSigmaInv i := by
  simp [irredundantTightEquiv]

/-- Forward evaluation of `irredundantTightEquiv` on `irredundantTightBondOne n`. -/
@[simp]
theorem irredundantTightEquiv_bondOne {n : ℕ} (hn : 2 ≤ n) :
    irredundantTightEquiv hn (irredundantTightBondOne n) = tightBond ⟨0, by omega⟩ := by
  simp [irredundantTightEquiv]

/-- Inverse evaluation of `irredundantTightEquiv` on `tightSigma i`. -/
@[simp]
theorem irredundantTightEquiv_symm_tightSigma {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    (irredundantTightEquiv hn).symm (tightSigma i) = irredundantTightSigma i := by
  simp [irredundantTightEquiv]

/-- Inverse evaluation of `irredundantTightEquiv` on `tightSigmaInv i`. -/
@[simp]
theorem irredundantTightEquiv_symm_tightSigmaInv {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    (irredundantTightEquiv hn).symm (tightSigmaInv i) = irredundantTightSigmaInv i := by
  simp [irredundantTightEquiv]

/-- Inverse evaluation of `irredundantTightEquiv` on `tightBond i`. -/
@[simp]
theorem irredundantTightEquiv_symm_tightBond {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    (irredundantTightEquiv hn).symm (tightBond i) =
      ofBraidToIrredundantTight n (tightShiftWord n hn i.1)⁻¹ *
        irredundantTightBondOne n *
        ofBraidToIrredundantTight n (tightShiftWord n hn i.1) := by
  simp [irredundantTightEquiv, shiftedBond]

end IrredundantTightEquiv

end IrredundantTight

section IrredundantSingular

/-- Generators for the single-crossing irredundant presentation of the singular braid monoid on
`n` strands: elementary crossings `σ i`, their inverses `σ i⁻¹`, and a single singular crossing
`τ_0`. -/
inductive IrredundantSingularGen (n : ℕ) : Type
  | sigma (i : Fin (n - 1))
  | sigmaInv (i : Fin (n - 1))
  | tauOne
  deriving DecidableEq

/-- Defining relations for the irredundant single-crossing presentation of `SingularBraidMonoid n`,
including two-sided monoid inverses for `σ i` and `σ i⁻¹`, Artin braid relations, and the four
single-crossing relations. -/
inductive IrredundantSingularRel (n : ℕ) :
    FreeMonoid (IrredundantSingularGen n) → FreeMonoid (IrredundantSingularGen n) → Prop
  | sigma_mul_inv (i : Fin (n - 1)) :
      IrredundantSingularRel n (.of (.sigma i) * .of (.sigmaInv i)) 1
  | inv_mul_sigma (i : Fin (n - 1)) :
      IrredundantSingularRel n (.of (.sigmaInv i) * .of (.sigma i)) 1
  | braid_comm {i j : Fin (n - 1)} (h : i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1) :
      IrredundantSingularRel n (.of (.sigma i) * .of (.sigma j)) (.of (.sigma j) * .of (.sigma i))
  | braid_adj (i : ℕ) (hi : i + 1 < n - 1) :
      IrredundantSingularRel n
        (.of (.sigma ⟨i, by omega⟩) * .of (.sigma ⟨i + 1, hi⟩) * .of (.sigma ⟨i, by omega⟩))
        (.of (.sigma ⟨i + 1, hi⟩) * .of (.sigma ⟨i, by omega⟩) * .of (.sigma ⟨i + 1, hi⟩))
  | tauOne_comm_conj (hn : 4 ≤ n) :
      IrredundantSingularRel n
        (.of .tauOne *
          ((.of (.sigmaInv ⟨1, by omega⟩) * .of (.sigmaInv ⟨2, by omega⟩) *
            .of (.sigmaInv ⟨0, by omega⟩) * .of (.sigmaInv ⟨1, by omega⟩)) *
           .of .tauOne *
           (.of (.sigma ⟨1, by omega⟩) * .of (.sigma ⟨0, by omega⟩) *
            .of (.sigma ⟨2, by omega⟩) * .of (.sigma ⟨1, by omega⟩))))
        (((.of (.sigmaInv ⟨1, by omega⟩) * .of (.sigmaInv ⟨2, by omega⟩) *
           .of (.sigmaInv ⟨0, by omega⟩) * .of (.sigmaInv ⟨1, by omega⟩)) *
          .of .tauOne *
          (.of (.sigma ⟨1, by omega⟩) * .of (.sigma ⟨0, by omega⟩) *
           .of (.sigma ⟨2, by omega⟩) * .of (.sigma ⟨1, by omega⟩))) *
         .of .tauOne)
  | tauOne_sigma_comm (j : Fin (n - 1)) (hj : 2 ≤ j.1) :
      IrredundantSingularRel n (.of .tauOne * .of (.sigma j)) (.of (.sigma j) * .of .tauOne)
  | tauOne_sigma_zero (hn : 2 ≤ n) :
      IrredundantSingularRel n
        (.of .tauOne * .of (.sigma ⟨0, by omega⟩))
        (.of (.sigma ⟨0, by omega⟩) * .of .tauOne)
  | tauOne_comm_conj_adj (hn : 3 ≤ n) :
      IrredundantSingularRel n
        (.of .tauOne *
          ((.of (.sigma ⟨1, by omega⟩) * .of (.sigma ⟨0, by omega⟩)) *
           (.of (.sigma ⟨0, by omega⟩) * .of (.sigma ⟨1, by omega⟩))))
        (((.of (.sigma ⟨1, by omega⟩) * .of (.sigma ⟨0, by omega⟩)) *
          (.of (.sigma ⟨0, by omega⟩) * .of (.sigma ⟨1, by omega⟩))) *
         .of .tauOne)

/-- The irredundant single-crossing presentation of the singular braid monoid on `n` strands. -/
abbrev IrredundantSingularMonoid (n : ℕ) : Type := PresentedMonoid (IrredundantSingularRel n)

/-- Elementary positive crossing `σ i` in `IrredundantSingularMonoid n`. -/
def irredundantSingularSigma {n : ℕ} (i : Fin (n - 1)) : IrredundantSingularMonoid n :=
  PresentedMonoid.of (IrredundantSingularRel n) (.sigma i)

/-- Elementary negative crossing `σ i⁻¹` in `IrredundantSingularMonoid n`. -/
def irredundantSingularSigmaInv {n : ℕ} (i : Fin (n - 1)) : IrredundantSingularMonoid n :=
  PresentedMonoid.of (IrredundantSingularRel n) (.sigmaInv i)

/-- The single singular crossing generator `τ_0` in `IrredundantSingularMonoid n`. -/
def singularTauOne (n : ℕ) : IrredundantSingularMonoid n :=
  PresentedMonoid.of (IrredundantSingularRel n) .tauOne

/-- Unfolding equation for `irredundantSingularSigma i`. -/
lemma irredundantSingularSigma_def {n : ℕ} (i : Fin (n - 1)) :
    irredundantSingularSigma i = PresentedMonoid.of (IrredundantSingularRel n) (.sigma i) := (rfl)

/-- Unfolding equation for `irredundantSingularSigmaInv i`. -/
lemma irredundantSingularSigmaInv_def {n : ℕ} (i : Fin (n - 1)) :
    irredundantSingularSigmaInv i =
      PresentedMonoid.of (IrredundantSingularRel n) (.sigmaInv i) := (rfl)

/-- Unfolding equation for `singularTauOne n`. -/
lemma singularTauOne_def (n : ℕ) :
    singularTauOne n = PresentedMonoid.of (IrredundantSingularRel n) .tauOne := (rfl)

/-- Right inverse relation `σ i * σ i⁻¹ = 1` in `IrredundantSingularMonoid n`. -/
@[simp]
theorem irredundantSingularSigma_mul_inv {n : ℕ} (i : Fin (n - 1)) :
    irredundantSingularSigma i * irredundantSingularSigmaInv i = 1 :=
  PresentedMonoid.mk_eq_mk_of_rel (.sigma_mul_inv i)

/-- Left inverse relation `σ i⁻¹ * σ i = 1` in `IrredundantSingularMonoid n`. -/
@[simp]
theorem irredundantSingularSigmaInv_mul {n : ℕ} (i : Fin (n - 1)) :
    irredundantSingularSigmaInv i * irredundantSingularSigma i = 1 :=
  PresentedMonoid.mk_eq_mk_of_rel (.inv_mul_sigma i)

/-- Distant Artin crossings commute in `IrredundantSingularMonoid n`. -/
theorem irredundantSingularSigma_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1) :
    irredundantSingularSigma i * irredundantSingularSigma j =
      irredundantSingularSigma j * irredundantSingularSigma i :=
  PresentedMonoid.mk_eq_mk_of_rel (.braid_comm h)

/-- Adjacent Artin crossings satisfy the braid relation in `IrredundantSingularMonoid n`. -/
theorem irredundantSingularSigma_braid {n : ℕ} (i : ℕ) (hi : i + 1 < n - 1) :
    irredundantSingularSigma ⟨i, by omega⟩ * irredundantSingularSigma ⟨i + 1, hi⟩ *
        irredundantSingularSigma ⟨i, by omega⟩ =
      irredundantSingularSigma ⟨i + 1, hi⟩ * irredundantSingularSigma ⟨i, by omega⟩ *
        irredundantSingularSigma ⟨i + 1, hi⟩ :=
  PresentedMonoid.mk_eq_mk_of_rel (.braid_adj i hi)

/-- Commutation of `τ_0` with the conjugate representing `τ_2` in `IrredundantSingularMonoid n`. -/
theorem singularTauOne_comm_conj {n : ℕ} (hn : 4 ≤ n) :
    let s0 := irredundantSingularSigma (n := n) ⟨0, by omega⟩
    let s1 := irredundantSingularSigma (n := n) ⟨1, by omega⟩
    let s2 := irredundantSingularSigma (n := n) ⟨2, by omega⟩
    let s0Inv := irredundantSingularSigmaInv (n := n) ⟨0, by omega⟩
    let s1Inv := irredundantSingularSigmaInv (n := n) ⟨1, by omega⟩
    let s2Inv := irredundantSingularSigmaInv (n := n) ⟨2, by omega⟩
    let t := singularTauOne n
    let w := s1 * s0 * s2 * s1
    let wInv := s1Inv * s2Inv * s0Inv * s1Inv
    t * (wInv * t * w) = (wInv * t * w) * t :=
  PresentedMonoid.mk_eq_mk_of_rel (.tauOne_comm_conj hn)

/-- Commutation of `τ_0` with positive crossings `σ j` for `2 ≤ j` in
`IrredundantSingularMonoid n`. -/
theorem singularTauOne_sigma_comm {n : ℕ} (j : Fin (n - 1)) (hj : 2 ≤ j.1) :
    singularTauOne n * irredundantSingularSigma j =
      irredundantSingularSigma j * singularTauOne n :=
  PresentedMonoid.mk_eq_mk_of_rel (.tauOne_sigma_comm j hj)

/-- Commutation of `τ_0` with `σ_0` in `IrredundantSingularMonoid n`. -/
theorem singularTauOne_sigma_zero {n : ℕ} (hn : 2 ≤ n) :
    singularTauOne n * irredundantSingularSigma ⟨0, by omega⟩ =
      irredundantSingularSigma ⟨0, by omega⟩ * singularTauOne n :=
  PresentedMonoid.mk_eq_mk_of_rel (.tauOne_sigma_zero hn)

/-- Commutation of `τ_0` with `(σ_1 * σ_0) * (σ_0 * σ_1)` in `IrredundantSingularMonoid n`. -/
theorem singularTauOne_comm_conj_adj {n : ℕ} (hn : 3 ≤ n) :
    let s0 := irredundantSingularSigma (n := n) ⟨0, by omega⟩
    let s1 := irredundantSingularSigma (n := n) ⟨1, by omega⟩
    let t := singularTauOne n
    t * ((s1 * s0) * (s0 * s1)) = ((s1 * s0) * (s0 * s1)) * t :=
  PresentedMonoid.mk_eq_mk_of_rel (.tauOne_comm_conj_adj hn)

/-- Universal property of `IrredundantSingularMonoid n`. -/
def irredundantSingularLift {n : ℕ} {M : Type*} [Monoid M]
    (s sInv : Fin (n - 1) → M) (t0 : M)
    (hmul : ∀ i, s i * sInv i = 1)
    (hinv : ∀ i, sInv i * s i = 1)
    (hbraid_comm : ∀ {i j : Fin (n - 1)},
      i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1 → s i * s j = s j * s i)
    (hbraid_adj : ∀ (i : ℕ) (hi : i + 1 < n - 1),
      s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ =
        s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩)
    (hconj : ∀ (hn : 4 ≤ n),
      let w := s ⟨1, by omega⟩ * s ⟨0, by omega⟩ * s ⟨2, by omega⟩ * s ⟨1, by omega⟩
      let wInv := sInv ⟨1, by omega⟩ * sInv ⟨2, by omega⟩ * sInv ⟨0, by omega⟩ *
        sInv ⟨1, by omega⟩
      t0 * (wInv * t0 * w) = (wInv * t0 * w) * t0)
    (hs_comm : ∀ (j : Fin (n - 1)), 2 ≤ j.1 → t0 * s j = s j * t0)
    (hs0 : ∀ (hn : 2 ≤ n), t0 * s ⟨0, by omega⟩ = s ⟨0, by omega⟩ * t0)
    (hadj : ∀ (hn : 3 ≤ n),
      t0 * ((s ⟨1, by omega⟩ * s ⟨0, by omega⟩) * (s ⟨0, by omega⟩ * s ⟨1, by omega⟩)) =
        ((s ⟨1, by omega⟩ * s ⟨0, by omega⟩) * (s ⟨0, by omega⟩ * s ⟨1, by omega⟩)) * t0) :
    IrredundantSingularMonoid n →* M :=
  PresentedMonoid.lift (fun g ↦ match g with
    | .sigma i => s i
    | .sigmaInv i => sInv i
    | .tauOne => t0) <| by
    intro x y hrel
    cases hrel with
    | sigma_mul_inv i => simp [hmul i]
    | inv_mul_sigma i => simp [hinv i]
    | braid_comm h => simp [hbraid_comm h]
    | braid_adj i hi => simp [hbraid_adj i hi]
    | tauOne_comm_conj hn => simp [hconj hn]
    | tauOne_sigma_comm j hj => simp [hs_comm j hj]
    | tauOne_sigma_zero hn => simp [hs0 hn]
    | tauOne_comm_conj_adj hn => simp [hadj hn]

/-- Evaluation of `irredundantSingularLift` on `irredundantSingularSigma i`. -/
@[simp]
theorem irredundantSingularLift_sigma {n : ℕ} {M : Type*} [Monoid M]
    (s sInv : Fin (n - 1) → M) (t0 : M)
    (hmul hinv hbraid_comm hbraid_adj hconj hs_comm hs0 hadj) (i : Fin (n - 1)) :
    irredundantSingularLift s sInv t0 hmul hinv hbraid_comm hbraid_adj hconj hs_comm hs0 hadj
      (irredundantSingularSigma i) = s i := by
  rw [irredundantSingularLift, irredundantSingularSigma_def, PresentedMonoid.lift_of]

/-- Evaluation of `irredundantSingularLift` on `irredundantSingularSigmaInv i`. -/
@[simp]
theorem irredundantSingularLift_sigmaInv {n : ℕ} {M : Type*} [Monoid M]
    (s sInv : Fin (n - 1) → M) (t0 : M)
    (hmul hinv hbraid_comm hbraid_adj hconj hs_comm hs0 hadj) (i : Fin (n - 1)) :
    irredundantSingularLift s sInv t0 hmul hinv hbraid_comm hbraid_adj hconj hs_comm hs0 hadj
      (irredundantSingularSigmaInv i) = sInv i := by
  rw [irredundantSingularLift, irredundantSingularSigmaInv_def, PresentedMonoid.lift_of]

/-- Evaluation of `irredundantSingularLift` on `singularTauOne n`. -/
@[simp]
theorem irredundantSingularLift_tauOne {n : ℕ} {M : Type*} [Monoid M]
    (s sInv : Fin (n - 1) → M) (t0 : M)
    (hmul hinv hbraid_comm hbraid_adj hconj hs_comm hs0 hadj) :
    irredundantSingularLift s sInv t0 hmul hinv hbraid_comm hbraid_adj hconj hs_comm hs0 hadj
      (singularTauOne n) = t0 := by
  rw [irredundantSingularLift, singularTauOne_def, PresentedMonoid.lift_of]

/-- Extensionality for monoid homomorphisms out of `IrredundantSingularMonoid n`. -/
@[ext]
theorem irredundantSingularHom_ext {n : ℕ} {M : Type*} [Monoid M]
    {φ ψ : IrredundantSingularMonoid n →* M}
    (hs : ∀ i, φ (irredundantSingularSigma i) = ψ (irredundantSingularSigma i))
    (hsInv : ∀ i, φ (irredundantSingularSigmaInv i) = ψ (irredundantSingularSigmaInv i))
    (ht : φ (singularTauOne n) = ψ (singularTauOne n)) :
    φ = ψ := by
  apply PresentedMonoid.ext
  rintro (i | i | _)
  · exact hs i
  · exact hsInv i
  · exact ht

/-- Canonical monoid homomorphism from `BraidGroup n` into `IrredundantSingularMonoid n`. -/
def ofBraidToIrredundantSingular (n : ℕ) : BraidGroup n →* IrredundantSingularMonoid n :=
  braidHomOfUnits irredundantSingularSigma irredundantSingularSigmaInv
    irredundantSingularSigma_mul_inv irredundantSingularSigmaInv_mul
    irredundantSingularSigma_comm irredundantSingularSigma_braid

/-- Evaluation of `ofBraidToIrredundantSingular` on `sigma i`. -/
@[simp]
theorem ofBraidToIrredundantSingular_sigma {n : ℕ} (i : Fin (n - 1)) :
    ofBraidToIrredundantSingular n (sigma i) = irredundantSingularSigma i := by
  rw [ofBraidToIrredundantSingular]
  exact braidHomOfUnits_sigma ..

/-- Evaluation of `ofBraidToIrredundantSingular` on `(sigma i)⁻¹`. -/
@[simp]
theorem ofBraidToIrredundantSingular_sigma_inv {n : ℕ} (i : Fin (n - 1)) :
    ofBraidToIrredundantSingular n (sigma i)⁻¹ = irredundantSingularSigmaInv i := by
  rw [ofBraidToIrredundantSingular]
  exact braidHomOfUnits_sigma_inv ..

/-- Canonical monoid isomorphism between `IrredundantSingularMonoid n` and
`IrredundantTightMonoid n` for all `n : ℕ`, sending `τ_0` to `b_0`. -/
def irredundantSingularToTightEquiv (n : ℕ) :
    IrredundantSingularMonoid n ≃* IrredundantTightMonoid n :=
  let toFun : IrredundantSingularMonoid n →* IrredundantTightMonoid n :=
    irredundantSingularLift irredundantTightSigma irredundantTightSigmaInv
      (irredundantTightBondOne n) irredundantTightSigma_mul_inv irredundantTightSigmaInv_mul
      irredundantTightSigma_comm irredundantTightSigma_braid irredundantTightBondOne_comm_conj
      irredundantTightBondOne_sigma_comm irredundantTightBondOne_sigma_zero
      irredundantTightBondOne_comm_conj_adj
  let invFun : IrredundantTightMonoid n →* IrredundantSingularMonoid n :=
    irredundantTightLift irredundantSingularSigma irredundantSingularSigmaInv
      (singularTauOne n) irredundantSingularSigma_mul_inv irredundantSingularSigmaInv_mul
      irredundantSingularSigma_comm irredundantSingularSigma_braid singularTauOne_comm_conj
      singularTauOne_sigma_comm singularTauOne_sigma_zero singularTauOne_comm_conj_adj
  { toFun := toFun
    invFun := invFun
    left_inv := by
      intro x
      change invFun.comp toFun x = MonoidHom.id (IrredundantSingularMonoid n) x
      refine DFunLike.congr_fun ?_ x
      exact irredundantSingularHom_ext (fun i ↦ by simp [toFun, invFun])
        (fun i ↦ by simp [toFun, invFun]) (by simp [toFun, invFun])
    right_inv := by
      intro x
      change toFun.comp invFun x = MonoidHom.id (IrredundantTightMonoid n) x
      refine DFunLike.congr_fun ?_ x
      exact irredundantTightHom_ext (fun i ↦ by simp [toFun, invFun])
        (fun i ↦ by simp [toFun, invFun]) (by simp [toFun, invFun])
    map_mul' := fun x y ↦ toFun.map_mul x y }

/-- Forward evaluation of `irredundantSingularToTightEquiv` on `irredundantSingularSigma i`. -/
@[simp]
theorem irredundantSingularToTightEquiv_sigma {n : ℕ} (i : Fin (n - 1)) :
    irredundantSingularToTightEquiv n (irredundantSingularSigma i) = irredundantTightSigma i := by
  simp [irredundantSingularToTightEquiv]

/-- Forward evaluation of `irredundantSingularToTightEquiv` on
`irredundantSingularSigmaInv i`. -/
@[simp]
theorem irredundantSingularToTightEquiv_sigmaInv {n : ℕ} (i : Fin (n - 1)) :
    irredundantSingularToTightEquiv n (irredundantSingularSigmaInv i) =
      irredundantTightSigmaInv i := by
  simp [irredundantSingularToTightEquiv]

/-- Forward evaluation of `irredundantSingularToTightEquiv` on `singularTauOne n`. -/
@[simp]
theorem irredundantSingularToTightEquiv_tauOne (n : ℕ) :
    irredundantSingularToTightEquiv n (singularTauOne n) = irredundantTightBondOne n := by
  simp [irredundantSingularToTightEquiv]

/-- Inverse evaluation of `irredundantSingularToTightEquiv` on `irredundantTightSigma i`. -/
@[simp]
theorem irredundantSingularToTightEquiv_symm_sigma {n : ℕ} (i : Fin (n - 1)) :
    (irredundantSingularToTightEquiv n).symm (irredundantTightSigma i) =
      irredundantSingularSigma i := by
  simp [irredundantSingularToTightEquiv]

/-- Inverse evaluation of `irredundantSingularToTightEquiv` on `irredundantTightSigmaInv i`. -/
@[simp]
theorem irredundantSingularToTightEquiv_symm_sigmaInv {n : ℕ} (i : Fin (n - 1)) :
    (irredundantSingularToTightEquiv n).symm (irredundantTightSigmaInv i) =
      irredundantSingularSigmaInv i := by
  simp [irredundantSingularToTightEquiv]

/-- Inverse evaluation of `irredundantSingularToTightEquiv` on `irredundantTightBondOne n`. -/
@[simp]
theorem irredundantSingularToTightEquiv_symm_bondOne (n : ℕ) :
    (irredundantSingularToTightEquiv n).symm (irredundantTightBondOne n) = singularTauOne n := by
  simp [irredundantSingularToTightEquiv]

/-- For `2 ≤ n`, the irredundant single-crossing presentation `IrredundantSingularMonoid n` is
isomorphic to the singular braid monoid `SingularBraidMonoid n`. -/
def irredundantSingularEquiv {n : ℕ} (hn : 2 ≤ n) :
    IrredundantSingularMonoid n ≃* SingularBraidMonoid n :=
  (irredundantSingularToTightEquiv n).trans
    ((irredundantTightEquiv hn).trans (singularToTightEquiv n).symm)

/-- Forward evaluation of `irredundantSingularEquiv` on `irredundantSingularSigma i`. -/
@[simp]
theorem irredundantSingularEquiv_sigma {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    irredundantSingularEquiv hn (irredundantSingularSigma i) = singularSigma i := by
  simp [irredundantSingularEquiv]

/-- Forward evaluation of `irredundantSingularEquiv` on `irredundantSingularSigmaInv i`. -/
@[simp]
theorem irredundantSingularEquiv_sigmaInv {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    irredundantSingularEquiv hn (irredundantSingularSigmaInv i) = singularSigmaInv i := by
  simp [irredundantSingularEquiv]

/-- Forward evaluation of `irredundantSingularEquiv` on `singularTauOne n`. -/
@[simp]
theorem irredundantSingularEquiv_tauOne {n : ℕ} (hn : 2 ≤ n) :
    irredundantSingularEquiv hn (singularTauOne n) = singularTau ⟨0, by omega⟩ := by
  simp [irredundantSingularEquiv]

/-- Inverse evaluation of `irredundantSingularEquiv` on `singularSigma i`. -/
@[simp]
theorem irredundantSingularEquiv_symm_singularSigma {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    (irredundantSingularEquiv hn).symm (singularSigma i) = irredundantSingularSigma i := by
  simp [irredundantSingularEquiv]

/-- Inverse evaluation of `irredundantSingularEquiv` on `singularSigmaInv i`. -/
@[simp]
theorem irredundantSingularEquiv_symm_singularSigmaInv {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    (irredundantSingularEquiv hn).symm (singularSigmaInv i) = irredundantSingularSigmaInv i := by
  simp [irredundantSingularEquiv]

/-- Inverse evaluation of `irredundantSingularEquiv` on `singularTau i`. -/
@[simp]
theorem irredundantSingularEquiv_symm_singularTau {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    (irredundantSingularEquiv hn).symm (singularTau i) =
      ofBraidToIrredundantSingular n (tightShiftWord n hn i.1)⁻¹ *
        singularTauOne n *
        ofBraidToIrredundantSingular n (tightShiftWord n hn i.1) := by
  have hcomp :
      (irredundantSingularToTightEquiv n).symm.toMonoidHom.comp (ofBraidToIrredundantTight n) =
        ofBraidToIrredundantSingular n :=
    braidMonoidHom_ext fun j ↦ by simp
  simp only [irredundantSingularEquiv, MulEquiv.symm_trans_apply, MulEquiv.symm_symm,
    singularToTightEquiv_singularTau, irredundantTightEquiv_symm_tightBond, map_mul,
    irredundantSingularToTightEquiv_symm_bondOne]
  have h1 := DFunLike.congr_fun hcomp (tightShiftWord n hn i.1)⁻¹
  have h2 := DFunLike.congr_fun hcomp (tightShiftWord n hn i.1)
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at h1 h2
  rw [h1, h2]

end IrredundantSingular

end Papers.arxiv_2609_35340
