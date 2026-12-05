module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenta Kasai, "Heuristic Search for
   Minimum-Distance Upper-Bound Witnesses in Quantum APM-LDPC Codes", arXiv:2604.15307 (v1),
   https://arxiv.org/abs/2604.15307v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Papers.arxiv_2604_15307.WitnessBase

/-!
# Affine Incidence and Tanner Girth-8 Criterion for `(3, 12)` APM-LDPC Codes

Closed-form affine check/variable incidence characterizations and a decidable `4`- and `6`-cycle
exclusion test proving exact `egirth = 8` and `girth = 8` on `(3, 12)` (`M = 6, J = 3`) affine
permutation matrix (APM) CSS codes for Kenta Kasai, *Heuristic Search for Minimum-Distance
Upper-Bound Witnesses in Quantum APM-LDPC Codes* (`arXiv:2604.15307v1`).

## Main declarations

* `affEval`, `affEdgeParams`, `aff6_quot_spec`, `hmat_entry_iff_var`, `hmat_entry_iff_chk`,
  `affEdgeParams_mod_dvd`: closed-form affine evaluation, modular reduction compatibility, and
  check/variable adjacency equivalences modulo any divisor `Q ∣ P`.
* `checkNo46Cycles`, `mkAff6HXCycle8`, `mkAff6HZCycle8`,
  `tannerGraph_egirth_girth_eq_eight_of_aff6`:
  decidable absence of `4`- and `6`-cycles combined with an explicit `8`-cycle yields exact
  `egirth = 8` and `girth = 8`.

## Source correspondence

* Section 1 & Section 3 (`ub_en.tex` lines 158--163, 368--391): standing girth-`8` property of
  the active `X` and `Z` Tanner graphs for `(3, 12)` affine APM codes.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_15307

open Matrix Finset

/-! ### Affine incidence tables and closed-form check/variable formulas -/

/-- Modular affine evaluation `(a * x + b) % Q` on natural numbers. -/
@[expose] def affEval (Q a b x : ℕ) : ℕ :=
  (a * x + b) % Q

/-- Defining equation for `affEval`. -/
theorem affEval_def (Q a b x : ℕ) : affEval Q a b x = (a * x + b) % Q := by
  unfold affEval
  rfl

/-- Natural-number affine parameters `((a_V, b_V), (a_C, b_C))` modulo `Q` for block `(i, k)` of
`H_X` (`isZ = false`) or `H_Z` (`isZ = true`), where `t \equiv a_V r + b_V \pmod Q` and
`r \equiv a_C t + b_C \pmod Q`. -/
@[expose] def affEdgeParams (Q : ℕ) (aF aFInv bF aG aGInv bG : Fin 6 → ℕ)
    (isZ : Bool) (i : Fin 3) (k : Fin 12) : (ℕ × ℕ) × (ℕ × ℕ) :=
  if !isZ then
    let u : Fin 6 := ⟨(k.val % 6 + 6 - i.val) % 6, Nat.mod_lt _ (by decide)⟩
    let (a, aInv, b) := if k.val < 6 then (aF u, aFInv u, bF u) else (aG u, aGInv u, bG u)
    ((a % Q, b % Q), (aInv % Q, (aInv * (Q - b % Q)) % Q))
  else
    let u : Fin 6 := ⟨(i.val + 6 - k.val % 6) % 6, Nat.mod_lt _ (by decide)⟩
    let (a, aInv, b) := if k.val < 6 then (aG u, aGInv u, bG u) else (aF u, aFInv u, bF u)
    ((aInv % Q, (aInv * (Q - b % Q)) % Q), (a % Q, b % Q))

/-- Defining equation for `affEdgeParams`. -/
theorem affEdgeParams_def (Q : ℕ) (aF aFInv bF aG aGInv bG : Fin 6 → ℕ)
    (isZ : Bool) (i : Fin 3) (k : Fin 12) :
    affEdgeParams Q aF aFInv bF aG aGInv bG isZ i k =
      if !isZ then
        let u : Fin 6 := ⟨(k.val % 6 + 6 - i.val) % 6, Nat.mod_lt _ (by decide)⟩
        let (a, aInv, b) := if k.val < 6 then (aF u, aFInv u, bF u) else (aG u, aGInv u, bG u)
        ((a % Q, b % Q), (aInv % Q, (aInv * (Q - b % Q)) % Q))
      else
        let u : Fin 6 := ⟨(i.val + 6 - k.val % 6) % 6, Nat.mod_lt _ (by decide)⟩
        let (a, aInv, b) := if k.val < 6 then (aG u, aGInv u, bG u) else (aF u, aFInv u, bF u)
        ((aInv % Q, (aInv * (Q - b % Q)) % Q), (a % Q, b % Q)) := by
  unfold affEdgeParams
  rfl

private lemma zmod_cast_eq_nat_of_dvd {P Q : ℕ} [NeZero P] (hdvd : Q ∣ P)
    {x : ZMod P} {n : ℕ} (hx : x.val = n) : (ZMod.cast x : ZMod Q) = (n : ZMod Q) := by
  change ZMod.castHom hdvd (ZMod Q) x = (n : ZMod Q)
  rw [← ZMod.natCast_zmod_val x, hx, map_natCast]

private lemma zmod_mul_inv_comm_zmod {Q : ℕ} {a aInv : ℕ}
    (hinv : (a * aInv) % Q = 1 % Q) : (a : ZMod Q) * (aInv : ZMod Q) = 1 := by
  rw [← Nat.cast_mul, ← ZMod.natCast_mod, hinv, ZMod.natCast_mod, Nat.cast_one]

/-- Parameter agreement on a divisor `Q ∣ P` from an affine table specification on `P`. -/
theorem aff6_quot_spec {P m Q : ℕ} [NeZero P] [NeZero Q] (A : AffineAPMFamily 6 P)
    (hP : P = m * Q) (aF bF aG bG : Fin 6 → ℕ)
    (hspec : ∀ u : Fin 6, (A.aF (u.val : ZMod 6) : ZMod P).val = aF u ∧
      (A.bF (u.val : ZMod 6)).val = bF u ∧ (A.aG (u.val : ZMod 6) : ZMod P).val = aG u ∧
      (A.bG (u.val : ZMod 6)).val = bG u) (u : Fin 6) :
    ((A.quotient m Q hP).aF (u.val : ZMod 6) : ZMod Q) = (aF u : ZMod Q) ∧
    (A.quotient m Q hP).bF (u.val : ZMod 6) = (bF u : ZMod Q) ∧
    ((A.quotient m Q hP).aG (u.val : ZMod 6) : ZMod Q) = (aG u : ZMod Q) ∧
    (A.quotient m Q hP).bG (u.val : ZMod 6) = (bG u : ZMod Q) := by
  have hdvd : Q ∣ P := hP ▸ dvd_mul_left Q m
  have hs := hspec u
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [AffineAPMFamily.quotient_aF] using zmod_cast_eq_nat_of_dvd hdvd hs.1
  · simpa [AffineAPMFamily.quotient_bF] using zmod_cast_eq_nat_of_dvd hdvd hs.2.1
  · simpa [AffineAPMFamily.quotient_aG] using zmod_cast_eq_nat_of_dvd hdvd hs.2.2.1
  · simpa [AffineAPMFamily.quotient_bG] using zmod_cast_eq_nat_of_dvd hdvd hs.2.2.2

private lemma aff_inv_pair_equiv {Q : ℕ} [NeZero Q] (a aInv b : ℕ)
    (hinv : (a * aInv) % Q = 1 % Q) (r t : Fin Q) :
    t.val = (a * r.val + b) % Q ↔
      r.val = (aInv % Q * t.val + (aInv * (Q - b % Q)) % Q) % Q := by
  have ha1 : (a : ZMod Q) * (aInv : ZMod Q) = 1 := zmod_mul_inv_comm_zmod hinv
  have hlt : b % Q ≤ Q := le_of_lt (Nat.mod_lt _ (NeZero.pos Q))
  have h1 : ((a * r.val + b) % Q : ZMod Q) = (a : ZMod Q) * r.val + b := by
    rw [ZMod.natCast_mod]
    push_cast
    rfl
  have h2 : ((aInv % Q * t.val + (aInv * (Q - b % Q)) % Q) % Q : ZMod Q) =
      (aInv : ZMod Q) * t.val - (aInv : ZMod Q) * b := by
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod,
      ZMod.natCast_mod, Nat.cast_mul, Nat.cast_sub hlt, ZMod.natCast_self, zero_sub,
      ZMod.natCast_mod]
    ring
  have hmod1 : ((a * r.val + b) % Q : ZMod Q).val = (a * r.val + b) % Q := by
    rw [ZMod.val_natCast, Nat.mod_mod]
  have hmod2 : ((aInv % Q * t.val + (aInv * (Q - b % Q)) % Q) % Q : ZMod Q).val =
      (aInv % Q * t.val + (aInv * (Q - b % Q)) % Q) % Q := by
    rw [ZMod.val_natCast, Nat.mod_mod]
  have htval : t.val = (t.val : ZMod Q).val := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt t.isLt]
  have hrval : r.val = (r.val : ZMod Q).val := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt r.isLt]
  conv_lhs => rw [htval, ← hmod1, (ZMod.val_injective Q).eq_iff]
  conv_rhs => rw [hrval, ← hmod2, (ZMod.val_injective Q).eq_iff]
  constructor
  · intro ht
    have ht' : (t.val : ZMod Q) = (a : ZMod Q) * r.val + b := by rw [ht]; exact h1
    calc (r.val : ZMod Q) = 1 * r.val := (one_mul _).symm
      _ = ((a : ZMod Q) * aInv) * r.val := by rw [ha1]
      _ = (aInv : ZMod Q) * ((a : ZMod Q) * r.val + b) - (aInv : ZMod Q) * b := by ring
      _ = (aInv : ZMod Q) * t.val - (aInv : ZMod Q) * b := by rw [ht']
      _ = _ := h2.symm
  · intro hr
    have hr' : (r.val : ZMod Q) = (aInv : ZMod Q) * t.val - (aInv : ZMod Q) * b := by
      rw [hr]; exact h2
    calc (t.val : ZMod Q) = 1 * t.val - (1 * b - b) := by ring
      _ = ((a : ZMod Q) * aInv) * t.val - (((a : ZMod Q) * aInv) * b - b) := by rw [ha1]
      _ = (a : ZMod Q) * ((aInv : ZMod Q) * t.val - (aInv : ZMod Q) * b) + b := by ring
      _ = (a : ZMod Q) * r.val + b := by rw [hr']
      _ = _ := h1.symm

private lemma aff_inv_pair_equiv_mod {Q : ℕ} [NeZero Q] (a aInv b : ℕ)
    (hinv : (a * aInv) % Q = 1 % Q) (r t : Fin Q) :
    t.val = (a % Q * r.val + b % Q) % Q ↔
      r.val = (aInv % Q * t.val + (aInv * (Q - b % Q)) % Q) % Q := by
  have hm : (a % Q * r.val + b % Q) % Q = (a * r.val + b) % Q := by
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  rw [hm]
  exact aff_inv_pair_equiv a aInv b hinv r t

private lemma aff_eval_eq_evalAff_val {Q : ℕ} [NeZero Q] (B : AffineAPMFamily 6 Q)
    (aF bF aG bG : Fin 6 → ℕ)
    (hspec : ∀ u : Fin 6, (B.aF (u.val : ZMod 6) : ZMod Q) = (aF u : ZMod Q) ∧
      B.bF (u.val : ZMod 6) = (bF u : ZMod Q) ∧
      (B.aG (u.val : ZMod 6) : ZMod Q) = (aG u : ZMod Q) ∧
      B.bG (u.val : ZMod 6) = (bG u : ZMod Q))
    (isF : Bool) (u : ZMod 6) (x : Fin Q) :
    (evalAff B isF u x).val =
      let uf : Fin 6 := ⟨u.val, ZMod.val_lt u⟩
      ((if isF then aF uf else aG uf) * x.val + (if isF then bF uf else bG uf)) % Q := by
  let uf : Fin 6 := ⟨u.val, ZMod.val_lt u⟩
  have hs := hspec uf
  have hu : (uf.val : ZMod 6) = u := ZMod.natCast_zmod_val u
  have haF : (B.aF u : ZMod Q) = (aF uf : ZMod Q) := hu ▸ hs.1
  have hbF : B.bF u = (bF uf : ZMod Q) := hu ▸ hs.2.1
  have haG : (B.aG u : ZMod Q) = (aG uf : ZMod Q) := hu ▸ hs.2.2.1
  have hbG : B.bG u = (bG uf : ZMod Q) := hu ▸ hs.2.2.2
  cases isF
  · change ((B.aG u : ZMod Q) * (x.val : ZMod Q) + B.bG u).val = (aG uf * x.val + bG uf) % Q
    rw [haG, hbG, ← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast]
  · change ((B.aF u : ZMod Q) * (x.val : ZMod Q) + B.bF u).val = (aF uf * x.val + bF uf) % Q
    rw [haF, hbF, ← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast]

/-- Closed-form variable-offset characterization of `H_X` / `H_Z` entries. -/
theorem hmat_entry_iff_var {Q : ℕ} [NeZero Q] (B : AffineAPMFamily 6 Q)
    (aF aFInv bF aG aGInv bG : Fin 6 → ℕ)
    (hspec : ∀ u : Fin 6, (B.aF (u.val : ZMod 6) : ZMod Q) = (aF u : ZMod Q) ∧
      B.bF (u.val : ZMod 6) = (bF u : ZMod Q) ∧
      (B.aG (u.val : ZMod 6) : ZMod Q) = (aG u : ZMod Q) ∧
      B.bG (u.val : ZMod 6) = (bG u : ZMod Q))
    (hinvF : ∀ u : Fin 6, (aF u * aFInv u) % Q = 1 % Q)
    (hinvG : ∀ u : Fin 6, (aG u * aGInv u) % Q = 1 % Q)
    (isZ : Bool) (c : Fin (3 * Q)) (v : Fin (2 * 6 * Q)) :
    (let C := B.toAPMFamily.toCSSDecomposition 3 (by decide)
      if isZ then C.HZ else C.HX) c v = 1 ↔
      let p := (affEdgeParams Q aF aFInv bF aG aGInv bG isZ c.divNat v.divNat).1
      v.modNat.val = affEval Q p.1 p.2 c.modNat.val := by
  have hlt6 : decide (v.divNat.divNat = 0) = decide (v.divNat.val < 6) :=
    Bool.eq_iff_iff.mpr (by
      rw [decide_eq_true_eq, decide_eq_true_eq, Fin.ext_iff, Fin.val_zero]
      exact Nat.div_eq_zero_iff_lt (by decide))
  cases isZ
  · simp only [Bool.false_eq_true, ↓reduceIte, affEdgeParams, Bool.not_false]
    rw [affineHX_apply, ite_one_zero_eq_one_iff, eq_comm, Fin.ext_iff,
      aff_eval_eq_evalAff_val B aF bF aG bG hspec, hlt6]
    let u : ZMod 6 := (v.divNat.modNat.val : ZMod 6) - (c.divNat.val : ZMod 6)
    have huf : (⟨u.val, ZMod.val_lt u⟩ : Fin 6) =
        ⟨(v.divNat.val % 6 + 6 - c.divNat.val) % 6, Nat.mod_lt _ (by decide)⟩ := Fin.ext (by
      change u.val = _
      exact zmod6_sub_nat v.divNat.modNat.val c.divNat.val
        (Nat.mod_lt _ (by decide)) (by omega))
    rw [huf]
    by_cases hv : v.divNat.val < 6
    · simp only [hv, decide_true, ↓reduceIte, affEval, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
      exact eq_comm
    · simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte, affEval,
        Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
      exact eq_comm
  · dsimp only [affEdgeParams]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [affineHZ_apply, ite_one_zero_eq_one_iff, eq_comm, Fin.ext_iff,
      aff_eval_eq_evalAff_val B aF bF aG bG hspec]
    have hne0 : decide (v.divNat.divNat ≠ 0) = !decide (v.divNat.val < 6) :=
      Bool.eq_iff_iff.mpr (by
        rw [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, ne_eq,
          Fin.ext_iff, Fin.val_zero]
        exact not_congr (Nat.div_eq_zero_iff_lt (by decide)))
    rw [hne0]
    let u : ZMod 6 := (c.divNat.val : ZMod 6) - (v.divNat.modNat.val : ZMod 6)
    let uf : Fin 6 := ⟨(c.divNat.val + 6 - v.divNat.val % 6) % 6, Nat.mod_lt _ (by decide)⟩
    have huf : (⟨u.val, ZMod.val_lt u⟩ : Fin 6) = uf := Fin.ext (by
      change u.val = _
      exact zmod6_sub_nat c.divNat.val v.divNat.modNat.val (by omega) (Nat.mod_lt _ (by decide)))
    rw [huf]
    dsimp only [affEval]
    by_cases hv : v.divNat.val < 6
    · simp only [hv, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [eq_comm]
      exact aff_inv_pair_equiv (aG uf) (aGInv uf) (bG uf) (hinvG uf) v.modNat c.modNat
    · simp only [hv, decide_false, Bool.not_false, ↓reduceIte]
      rw [eq_comm]
      exact aff_inv_pair_equiv (aF uf) (aFInv uf) (bF uf) (hinvF uf) v.modNat c.modNat

/-- Closed-form check-offset characterization of `H_X` / `H_Z` entries. -/
theorem hmat_entry_iff_chk {Q : ℕ} [NeZero Q] (B : AffineAPMFamily 6 Q)
    (aF aFInv bF aG aGInv bG : Fin 6 → ℕ)
    (hspec : ∀ u : Fin 6, (B.aF (u.val : ZMod 6) : ZMod Q) = (aF u : ZMod Q) ∧
      B.bF (u.val : ZMod 6) = (bF u : ZMod Q) ∧
      (B.aG (u.val : ZMod 6) : ZMod Q) = (aG u : ZMod Q) ∧
      B.bG (u.val : ZMod 6) = (bG u : ZMod Q))
    (hinvF : ∀ u : Fin 6, (aF u * aFInv u) % Q = 1 % Q)
    (hinvG : ∀ u : Fin 6, (aG u * aGInv u) % Q = 1 % Q)
    (isZ : Bool) (c : Fin (3 * Q)) (v : Fin (2 * 6 * Q)) :
    (let C := B.toAPMFamily.toCSSDecomposition 3 (by decide)
      if isZ then C.HZ else C.HX) c v = 1 ↔
      let p := (affEdgeParams Q aF aFInv bF aG aGInv bG isZ c.divNat v.divNat).2
      c.modNat.val = affEval Q p.1 p.2 v.modNat.val := by
  rw [hmat_entry_iff_var B aF aFInv bF aG aGInv bG hspec hinvF hinvG isZ c v]
  dsimp only [affEdgeParams, affEval]
  cases isZ
  · simp only [Bool.not_false, ↓reduceIte]
    let uf : Fin 6 := ⟨(v.divNat.val % 6 + 6 - c.divNat.val) % 6, Nat.mod_lt _ (by decide)⟩
    by_cases hv : v.divNat.val < 6
    · simp only [hv, ↓reduceIte]
      exact aff_inv_pair_equiv_mod (aF uf) (aFInv uf) (bF uf) (hinvF uf) c.modNat v.modNat
    · simp only [hv, ↓reduceIte]
      exact aff_inv_pair_equiv_mod (aG uf) (aGInv uf) (bG uf) (hinvG uf) c.modNat v.modNat
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    let uf : Fin 6 := ⟨(c.divNat.val + 6 - v.divNat.val % 6) % 6, Nat.mod_lt _ (by decide)⟩
    by_cases hv : v.divNat.val < 6
    · simp only [hv, ↓reduceIte]
      exact (aff_inv_pair_equiv_mod (aG uf) (aGInv uf) (bG uf) (hinvG uf) v.modNat c.modNat).symm
    · simp only [hv, ↓reduceIte]
      exact (aff_inv_pair_equiv_mod (aF uf) (aFInv uf) (bF uf) (hinvF uf) v.modNat c.modNat).symm

/-- Compatibility of `affEdgeParams` and `affEval` with modular reduction modulo `Q ∣ P`. -/
theorem affEdgeParams_mod_dvd {P Q : ℕ} [NeZero P] [NeZero Q] (hdvd : Q ∣ P)
    (aF aFInv bF aG aGInv bG : Fin 6 → ℕ) (isZ : Bool) (i : Fin 3) (k : Fin 12) (x : ℕ) :
    let pP := affEdgeParams P aF aFInv bF aG aGInv bG isZ i k
    let pQ := affEdgeParams Q aF aFInv bF aG aGInv bG isZ i k
    affEval P pP.1.1 pP.1.2 x % Q = affEval Q pQ.1.1 pQ.1.2 (x % Q) ∧
    affEval P pP.2.1 pP.2.2 x % Q = affEval Q pQ.2.1 pQ.2.2 (x % Q) := by
  have hmodQ : ∀ n : ℕ, ((n % P : ℕ) : ZMod Q) = (n : ZMod Q) := fun n ↦ by
    have h1 : ((n % P : ℕ) : ZMod P) = (n : ZMod P) := ZMod.natCast_mod n P
    have h2 := congrArg (ZMod.castHom hdvd (ZMod Q)) h1
    simpa only [map_natCast] using h2
  have hpair : ∀ (a aInv b : ℕ),
      ((a % P * x + b % P) % P) % Q = (a % Q * (x % Q) + b % Q) % Q ∧
      ((aInv % P * x + (aInv * (P - b % P)) % P) % P) % Q =
        (aInv % Q * (x % Q) + (aInv * (Q - b % Q)) % Q) % Q := fun a aInv b ↦ by
    constructor
    · rw [Nat.mod_mod_of_dvd _ hdvd]
      simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod]
    · rw [Nat.mod_mod_of_dvd _ hdvd]
      have h1 : ((aInv % P * x + (aInv * (P - b % P)) % P : ℕ) : ZMod Q) =
          ((aInv % Q * (x % Q) + (aInv * (Q - b % Q)) % Q : ℕ) : ZMod Q) := by
        rw [Nat.cast_add, Nat.cast_mul, hmodQ, hmodQ, Nat.cast_mul,
          Nat.cast_sub (le_of_lt (Nat.mod_lt _ (NeZero.pos P))),
          (ZMod.natCast_eq_zero_iff P Q).mpr hdvd, zero_sub, hmodQ,
          Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod, ZMod.natCast_mod, ZMod.natCast_mod,
          Nat.cast_mul, Nat.cast_sub (le_of_lt (Nat.mod_lt _ (NeZero.pos Q))),
          ZMod.natCast_self, zero_sub, ZMod.natCast_mod]
      have h2 := congrArg ZMod.val h1
      rwa [ZMod.val_natCast, ZMod.val_natCast] at h2
  cases isZ
  · simp only [affEdgeParams, Bool.not_false, ↓reduceIte, affEval]
    by_cases hk : k.val < 6
    · simpa [hk] using hpair _ _ _
    · simpa [hk] using hpair _ _ _
  · simp only [affEdgeParams, Bool.not_true, Bool.false_eq_true, ↓reduceIte, affEval]
    by_cases hk : k.val < 6
    · simpa [hk] using (hpair _ _ _).symm
    · simpa [hk] using (hpair _ _ _).symm

/-! ### `(3, 12)` Tanner graph girth-8 criterion -/

/-- Compose two modular affine transformations `(p_2 \circ p_1) \pmod P`. -/
@[expose] def compAff (P : ℕ) (p q : ℕ × ℕ) : ℕ × ℕ :=
  ((q.1 * p.1) % P, (q.1 * p.2 + q.2) % P)

/-- Two-step check-to-check affine transition along block `(i_0, k_0, i_1)` modulo `P`. -/
@[expose] def twoStepAff (P : ℕ) (aF aFInv bF aG aGInv bG : Fin 6 → ℕ)
    (isZ : Bool) (i₀ : Fin 3) (k₀ : Fin 12) (i₁ : Fin 3) : ℕ × ℕ :=
  compAff P (affEdgeParams P aF aFInv bF aG aGInv bG isZ i₀ k₀).1
    (affEdgeParams P aF aFInv bF aG aGInv bG isZ i₁ k₀).2

/-- Decide whether `x \mapsto a x + b \pmod P` has no fixed points via
`b % \gcd(1 - a, P) \ne 0`. -/
@[expose] def affNoFixPt (P : ℕ) (p : ℕ × ℕ) : Bool :=
  decide (p.2 % Nat.gcd ((1 + P - p.1 % P) % P) P ≠ 0)

/-- Decidable check verifying absence of `4`-cycles and `6`-cycles in the active `X` (`isZ = false`)
or `Z` (`isZ = true`) Tanner graph of a `(3, 12)` affine APM code. -/
@[expose] def checkNo46Cycles (P : ℕ) (aF aFInv bF aG aGInv bG : Fin 6 → ℕ)
    (isZ : Bool) : Bool :=
  let no4 := (List.finRange 3).all fun i₀ ↦ (List.finRange 3).all fun i₁ ↦
    if i₀ = i₁ then true else
      (List.finRange 12).all fun k₀ ↦ (List.finRange 12).all fun k₁ ↦
        if k₀ = k₁ then true else
          affNoFixPt P (compAff P
            (twoStepAff P aF aFInv bF aG aGInv bG isZ i₀ k₀ i₁)
            (twoStepAff P aF aFInv bF aG aGInv bG isZ i₁ k₁ i₀))
  let no6 := (List.finRange 3).all fun i₀ ↦ (List.finRange 3).all fun i₁ ↦
    (List.finRange 3).all fun i₂ ↦
      if i₀ = i₁ || i₁ = i₂ || i₂ = i₀ then true else
        (List.finRange 12).all fun k₀ ↦ (List.finRange 12).all fun k₁ ↦
          (List.finRange 12).all fun k₂ ↦
            if k₀ = k₁ || k₁ = k₂ || k₂ = k₀ then true else
              affNoFixPt P (compAff P (compAff P
                (twoStepAff P aF aFInv bF aG aGInv bG isZ i₀ k₀ i₁)
                (twoStepAff P aF aFInv bF aG aGInv bG isZ i₁ k₁ i₂))
                (twoStepAff P aF aFInv bF aG aGInv bG isZ i₂ k₂ i₀))
  no4 && no6

private lemma no_fixpt_of_affNoFixPt {P : ℕ} [NeZero P] {a b : ℕ} (r : Fin P)
    (hno : affNoFixPt P (a, b) = true)
    (hfix : r.val = (a * r.val + b) % P) : False := by
  have hc : (1 + P - a % P) % P = ((1 : ZMod P) - (a : ZMod P)).val := by
    have hlt : a % P < P := Nat.mod_lt _ (NeZero.pos P)
    have hle : a % P ≤ 1 + P := by omega
    rw [← ZMod.natCast_mod a P, ← ZMod.val_natCast (n := P) (1 + P - a % P)]
    congr 1
    rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero, Nat.cast_one]
  have hmul : ((1 : ZMod P) - (a : ZMod P)) * (r.val : ZMod P) = (b : ZMod P) := by
    have hr : (r.val : ZMod P) = (a : ZMod P) * (r.val : ZMod P) + (b : ZMod P) := by
      have hr' := congrArg (Nat.cast (R := ZMod P)) hfix
      simpa [ZMod.natCast_mod] using hr'
    calc ((1 : ZMod P) - (a : ZMod P)) * (r.val : ZMod P)
        = (r.val : ZMod P) - (a : ZMod P) * (r.val : ZMod P) := by ring
      _ = ((a : ZMod P) * (r.val : ZMod P) + (b : ZMod P)) - (a : ZMod P) * (r.val : ZMod P) := by
          conv_lhs => arg 1; rw [hr]
      _ = (b : ZMod P) := by ring
  set c : ZMod P := (1 : ZMod P) - (a : ZMod P)
  set g : ℕ := Nat.gcd c.val P
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right c.val (NeZero.pos P)
  have : NeZero g := ⟨Nat.ne_of_gt hg_pos⟩
  let f : ZMod P →+* ZMod g := ZMod.castHom (Nat.gcd_dvd_right c.val P) (ZMod g)
  have hcg : f c = 0 := by
    change (ZMod.cast c : ZMod g) = 0
    rw [zmod_cast_eq_nat_of_dvd (Nat.gcd_dvd_right c.val P) rfl]
    exact (ZMod.natCast_eq_zero_iff c.val g).mpr (Nat.gcd_dvd_left c.val P)
  have hfg := congrArg f hmul
  rw [map_mul, hcg, zero_mul, map_natCast] at hfg
  have hdvd : g ∣ b := (ZMod.natCast_eq_zero_iff b g).mp hfg.symm
  have hmod0 : b % g = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hne0 := of_decide_eq_true hno
  dsimp only [affNoFixPt] at hne0
  rw [hc] at hne0
  exact hne0 hmod0

private lemma tannerGraph_walk_isLeft_iff_even {m n : ℕ}
    {H : Matrix (Fin m) (Fin n) (ZMod 2)} {u v : Fin m ⊕ Fin n}
    (w : (tannerGraph H).Walk u v) : (u.isLeft = v.isLeft) ↔ Even w.length := by
  induction w with
  | nil => simp
  | @cons x y z hadj _ ih =>
    have hflip : x.isLeft = !y.isLeft := by
      rcases x <;> rcases y <;> first | rfl | exact hadj.elim
    simp only [SimpleGraph.Walk.length_cons, Nat.even_add_one, ← ih, hflip]
    cases y.isLeft <;> cases z.isLeft <;> decide

private lemma aff_comp_step {P : ℕ} {x y z : Fin P} {p₁ p₂ : ℕ × ℕ}
    (h1 : y.val = affEval P p₁.1 p₁.2 x.val) (h2 : z.val = affEval P p₂.1 p₂.2 y.val) :
    z.val = affEval P (compAff P p₁ p₂).1 (compAff P p₁ p₂).2 x.val := by
  have hz : (z.val : ZMod P) =
      (((compAff P p₁ p₂).1 * x.val + (compAff P p₁ p₂).2 : ℕ) : ZMod P) := by
    have h1z : (y.val : ZMod P) = (p₁.1 : ZMod P) * x.val + p₁.2 := by
      have := congrArg (Nat.cast (R := ZMod P)) h1
      simpa [affEval, ZMod.natCast_mod] using this
    have h2z : (z.val : ZMod P) = (p₂.1 : ZMod P) * y.val + p₂.2 := by
      have := congrArg (Nat.cast (R := ZMod P)) h2
      simpa [affEval, ZMod.natCast_mod] using this
    rw [h2z, h1z]
    dsimp only [compAff]
    push_cast [ZMod.natCast_mod]
    ring
  have hval := congrArg ZMod.val hz
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt z.isLt] at hval
  exact hval

private lemma aff_chk_var_chk_step {Q : ℕ} [NeZero Q] (B : AffineAPMFamily 6 Q)
    (aF aFInv bF aG aGInv bG : Fin 6 → ℕ)
    (hspec : ∀ u : Fin 6, (B.aF (u.val : ZMod 6) : ZMod Q) = (aF u : ZMod Q) ∧
      B.bF (u.val : ZMod 6) = (bF u : ZMod Q) ∧
      (B.aG (u.val : ZMod 6) : ZMod Q) = (aG u : ZMod Q) ∧
      B.bG (u.val : ZMod 6) = (bG u : ZMod Q))
    (hinvF : ∀ u : Fin 6, (aF u * aFInv u) % Q = 1 % Q)
    (hinvG : ∀ u : Fin 6, (aG u * aGInv u) % Q = 1 % Q)
    (isZ : Bool) {c₀ c₁ : Fin (3 * Q)} {v₀ : Fin (2 * 6 * Q)}
    (H : Matrix (Fin (3 * Q)) (Fin (2 * 6 * Q)) (ZMod 2))
    (hH : H = if isZ then (B.toAPMFamily.toCSSDecomposition 3 (by decide)).HZ
      else (B.toAPMFamily.toCSSDecomposition 3 (by decide)).HX)
    (hc₀ : H c₀ v₀ = 1) (hc₁ : H c₁ v₀ = 1) :
    c₁.modNat.val = affEval Q
      (twoStepAff Q aF aFInv bF aG aGInv bG isZ c₀.divNat v₀.divNat c₁.divNat).1
      (twoStepAff Q aF aFInv bF aG aGInv bG isZ c₀.divNat v₀.divNat c₁.divNat).2
      c₀.modNat.val := by
  subst hH
  have hv := (hmat_entry_iff_var B aF aFInv bF aG aGInv bG hspec hinvF hinvG isZ c₀ v₀).mp hc₀
  have hc := (hmat_entry_iff_chk B aF aFInv bF aG aGInv bG hspec hinvF hinvG isZ c₁ v₀).mp hc₁
  exact aff_comp_step hv hc

private lemma aff_divNat_ne_of_adj {Q : ℕ} [NeZero Q] (B : AffineAPMFamily 6 Q)
    (aF aFInv bF aG aGInv bG : Fin 6 → ℕ)
    (hspec : ∀ u : Fin 6, (B.aF (u.val : ZMod 6) : ZMod Q) = (aF u : ZMod Q) ∧
      B.bF (u.val : ZMod 6) = (bF u : ZMod Q) ∧
      (B.aG (u.val : ZMod 6) : ZMod Q) = (aG u : ZMod Q) ∧
      B.bG (u.val : ZMod 6) = (bG u : ZMod Q))
    (hinvF : ∀ u : Fin 6, (aF u * aFInv u) % Q = 1 % Q)
    (hinvG : ∀ u : Fin 6, (aG u * aGInv u) % Q = 1 % Q)
    (isZ : Bool) {c₁ c₂ : Fin (3 * Q)} {v : Fin (2 * 6 * Q)}
    (H : Matrix (Fin (3 * Q)) (Fin (2 * 6 * Q)) (ZMod 2))
    (hH : H = if isZ then (B.toAPMFamily.toCSSDecomposition 3 (by decide)).HZ
      else (B.toAPMFamily.toCSSDecomposition 3 (by decide)).HX)
    (h1 : H c₁ v = 1) (h2 : H c₂ v = 1) (hne : c₁ ≠ c₂) :
    c₁.divNat ≠ c₂.divNat := fun hdiv ↦ hne ((activeRowEquiv 3 Q).symm.injective (by
  subst hH
  have e1 := (hmat_entry_iff_chk B aF aFInv bF aG aGInv bG hspec hinvF hinvG isZ c₁ v).mp h1
  have e2 := (hmat_entry_iff_chk B aF aFInv bF aG aGInv bG hspec hinvF hinvG isZ c₂ v).mp h2
  rw [activeRowEquiv_symm_apply, activeRowEquiv_symm_apply]
  refine Prod.ext hdiv (Fin.ext ?_)
  rw [e1, e2, hdiv]))

private lemma aff_var_divNat_ne_of_adj {Q : ℕ} [NeZero Q] (B : AffineAPMFamily 6 Q)
    (aF aFInv bF aG aGInv bG : Fin 6 → ℕ)
    (hspec : ∀ u : Fin 6, (B.aF (u.val : ZMod 6) : ZMod Q) = (aF u : ZMod Q) ∧
      B.bF (u.val : ZMod 6) = (bF u : ZMod Q) ∧
      (B.aG (u.val : ZMod 6) : ZMod Q) = (aG u : ZMod Q) ∧
      B.bG (u.val : ZMod 6) = (bG u : ZMod Q))
    (hinvF : ∀ u : Fin 6, (aF u * aFInv u) % Q = 1 % Q)
    (hinvG : ∀ u : Fin 6, (aG u * aGInv u) % Q = 1 % Q)
    (isZ : Bool) {c : Fin (3 * Q)} {v₁ v₂ : Fin (2 * 6 * Q)}
    (H : Matrix (Fin (3 * Q)) (Fin (2 * 6 * Q)) (ZMod 2))
    (hH : H = if isZ then (B.toAPMFamily.toCSSDecomposition 3 (by decide)).HZ
      else (B.toAPMFamily.toCSSDecomposition 3 (by decide)).HX)
    (h1 : H c v₁ = 1) (h2 : H c v₂ = 1) (hne : v₁ ≠ v₂) :
    v₁.divNat ≠ v₂.divNat := fun hdiv ↦ hne (finProdFinEquiv.symm.injective (by
  subst hH
  have e1 := (hmat_entry_iff_var B aF aFInv bF aG aGInv bG hspec hinvF hinvG isZ c v₁).mp h1
  have e2 := (hmat_entry_iff_var B aF aFInv bF aG aGInv bG hspec hinvF hinvG isZ c v₂).mp h2
  change (v₁.divNat, v₁.modNat) = (v₂.divNat, v₂.modNat)
  refine Prod.ext hdiv (Fin.ext ?_)
  rw [e1, e2, hdiv]))

/-- Build a closed `8`-walk in the active `X` Tanner graph from a `Bool` edge check. -/
@[expose] def mkAff6HXCycle8 {P : ℕ} [NeZero P] (A : AffineAPMFamily 6 P)
    (aF bF aG bG : Fin 6 → ℕ)
    (hspec : ∀ u : Fin 6, (A.aF (u.val : ZMod 6) : ZMod P).val = aF u ∧
      (A.bF (u.val : ZMod 6)).val = bF u ∧ (A.aG (u.val : ZMod 6) : ZMod P).val = aG u ∧
      (A.bG (u.val : ZMod 6)).val = bG u)
    (v₀ : Fin (2 * 6 * P)) (c₀ : Fin (3 * P)) (v₁ : Fin (2 * 6 * P)) (c₁ : Fin (3 * P))
    (v₂ : Fin (2 * 6 * P)) (c₂ : Fin (3 * P)) (v₃ : Fin (2 * 6 * P)) (c₃ : Fin (3 * P))
    (h : [(c₀, v₀), (c₀, v₁), (c₁, v₁), (c₁, v₂), (c₂, v₂),
          (c₂, v₃), (c₃, v₃), (c₃, v₀)].all (fun p ↦
      let blk := p.2.val / P
      let uf : Fin 6 := ⟨(blk % 6 + 6 - p.1.divNat.val) % 6, Nat.mod_lt _ (by decide)⟩
      let res := if blk / 6 = 0 then (aF uf * p.1.modNat.val + bF uf) % P
        else (aG uf * p.1.modNat.val + bG uf) % P
      decide (res = p.2.val % P)) = true) :
    (tannerGraph (A.toAPMFamily.toCSSDecomposition 3 (by decide)).HX).Walk (.inr v₀) (.inr v₀) :=
  have edge : ∀ (c : Fin (3 * P)) (v : Fin (2 * 6 * P)),
      (c, v) ∈ [(c₀, v₀), (c₀, v₁), (c₁, v₁), (c₁, v₂), (c₂, v₂),
        (c₂, v₃), (c₃, v₃), (c₃, v₀)] →
      (A.toAPMFamily.toCSSDecomposition 3 (by decide)).HX c v = 1 := fun c v hmem ↦ by
    have hchk := of_decide_eq_true (List.all_eq_true.mp h (c, v) hmem)
    rw [affineHX_apply, ite_one_zero_eq_one_iff, eq_comm, Fin.ext_iff,
      aff_eval_eq_evalAff_val A aF bF aG bG (fun u ↦ by
        have hs := hspec u
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [← hs.1, ZMod.natCast_zmod_val]
        · rw [← hs.2.1, ZMod.natCast_zmod_val]
        · rw [← hs.2.2.1, ZMod.natCast_zmod_val]
        · rw [← hs.2.2.2, ZMod.natCast_zmod_val])]
    let u : ZMod 6 := (v.divNat.modNat.val : ZMod 6) - (c.divNat.val : ZMod 6)
    have huf : (⟨u.val, ZMod.val_lt u⟩ : Fin 6) =
        ⟨(v.val / P % 6 + 6 - c.divNat.val) % 6, Nat.mod_lt _ (by decide)⟩ := Fin.ext (by
      change u.val = _
      exact zmod6_sub_nat v.divNat.modNat.val c.divNat.val (Nat.mod_lt _ (by decide)) (by omega))
    rw [huf]
    by_cases hb : v.val / P / 6 = 0
    · have h0 : v.divNat.divNat = 0 := Fin.ext hb
      simpa [h0, hb] using hchk
    · have h0 : v.divNat.divNat ≠ 0 := fun hz ↦ hb (congrArg Fin.val hz)
      simpa [h0, hb] using hchk
  mkCycle8 _ (.inr v₀) (.inl c₀) (.inr v₁) (.inl c₁) (.inr v₂) (.inl c₂) (.inr v₃) (.inl c₃)
    (edge c₀ v₀ (by simp)) (edge c₀ v₁ (by simp)) (edge c₁ v₁ (by simp)) (edge c₁ v₂ (by simp))
    (edge c₂ v₂ (by simp)) (edge c₂ v₃ (by simp)) (edge c₃ v₃ (by simp)) (edge c₃ v₀ (by simp))

/-- Build a closed `8`-walk in the active `Z` Tanner graph from a `Bool` edge check. -/
@[expose] def mkAff6HZCycle8 {P : ℕ} [NeZero P] (A : AffineAPMFamily 6 P)
    (aF bF aG bG : Fin 6 → ℕ)
    (hspec : ∀ u : Fin 6, (A.aF (u.val : ZMod 6) : ZMod P).val = aF u ∧
      (A.bF (u.val : ZMod 6)).val = bF u ∧ (A.aG (u.val : ZMod 6) : ZMod P).val = aG u ∧
      (A.bG (u.val : ZMod 6)).val = bG u)
    (v₀ : Fin (2 * 6 * P)) (c₀ : Fin (3 * P)) (v₁ : Fin (2 * 6 * P)) (c₁ : Fin (3 * P))
    (v₂ : Fin (2 * 6 * P)) (c₂ : Fin (3 * P)) (v₃ : Fin (2 * 6 * P)) (c₃ : Fin (3 * P))
    (h : [(c₀, v₀), (c₀, v₁), (c₁, v₁), (c₁, v₂), (c₂, v₂),
          (c₂, v₃), (c₃, v₃), (c₃, v₀)].all (fun p ↦
      decide (p.1.modNat.val = evalNatHZ P P aF bF aG bG p.1.divNat.val p.2.val)) = true) :
    (tannerGraph (A.toAPMFamily.toCSSDecomposition 3 (by decide)).HZ).Walk (.inr v₀) (.inr v₀) :=
  have hq1 : A.quotient 1 P (one_mul P).symm = A := by
    ext u <;> simp only [AffineAPMFamily.quotient_aF, AffineAPMFamily.quotient_bF,
      AffineAPMFamily.quotient_aG, AffineAPMFamily.quotient_bG,
      zmod_cast_eq_natCast (one_mul P).symm, ZMod.natCast_zmod_val]
  have edge : ∀ (c : Fin (3 * P)) (v : Fin (2 * 6 * P)),
      (c, v) ∈ [(c₀, v₀), (c₀, v₁), (c₁, v₁), (c₁, v₂), (c₂, v₂),
        (c₂, v₃), (c₃, v₃), (c₃, v₀)] →
      (A.toAPMFamily.toCSSDecomposition 3 (by decide)).HZ c v = 1 := fun c v hmem ↦ by
    have hchk := of_decide_eq_true (List.all_eq_true.mp h (c, v) hmem)
    refine (affineHZ_eq_one_iff_evalHZNbVal A 3 (by decide) c v).mpr (Fin.ext ?_)
    have hev := evalHZNbVal_quot_val A (m := 1) (Q := P) (one_mul P).symm
      aF bF aG bG hspec c.divNat v
    rw [hq1] at hev
    exact hchk.trans hev.symm
  mkCycle8 _ (.inr v₀) (.inl c₀) (.inr v₁) (.inl c₁) (.inr v₂) (.inl c₂) (.inr v₃) (.inl c₃)
    (edge c₀ v₀ (by simp)) (edge c₀ v₁ (by simp)) (edge c₁ v₁ (by simp)) (edge c₁ v₂ (by simp))
    (edge c₂ v₂ (by simp)) (edge c₂ v₃ (by simp)) (edge c₃ v₃ (by simp)) (edge c₃ v₀ (by simp))

private lemma tannerGraph_no46_le_egirth {P : ℕ} [NeZero P] (A : AffineAPMFamily 6 P)
    (aF aFInv bF aG aGInv bG : Fin 6 → ℕ)
    (hspec : ∀ u : Fin 6, (A.aF (u.val : ZMod 6) : ZMod P).val = aF u ∧
      (A.bF (u.val : ZMod 6)).val = bF u ∧ (A.aG (u.val : ZMod 6) : ZMod P).val = aG u ∧
      (A.bG (u.val : ZMod 6)).val = bG u)
    (hinvF : ∀ u : Fin 6, (aF u * aFInv u) % P = 1 % P)
    (hinvG : ∀ u : Fin 6, (aG u * aGInv u) % P = 1 % P)
    (isZ : Bool) (hno46 : checkNo46Cycles P aF aFInv bF aG aGInv bG isZ = true) :
    (8 : ℕ∞) ≤ (tannerGraph (if isZ then
      (A.toAPMFamily.toCSSDecomposition 3 (by decide)).HZ
    else (A.toAPMFamily.toCSSDecomposition 3 (by decide)).HX)).egirth := by
  let H := if isZ then (A.toAPMFamily.toCSSDecomposition 3 (by decide)).HZ
    else (A.toAPMFamily.toCSSDecomposition 3 (by decide)).HX
  have hspecZ : ∀ u : Fin 6, (A.aF (u.val : ZMod 6) : ZMod P) = (aF u : ZMod P) ∧
      A.bF (u.val : ZMod 6) = (bF u : ZMod P) ∧
      (A.aG (u.val : ZMod 6) : ZMod P) = (aG u : ZMod P) ∧
      A.bG (u.val : ZMod 6) = (bG u : ZMod P) := fun u ↦ by
    have hs := hspec u
    exact ⟨by rw [← hs.1, ZMod.natCast_zmod_val], by rw [← hs.2.1, ZMod.natCast_zmod_val],
      by rw [← hs.2.2.1, ZMod.natCast_zmod_val], by rw [← hs.2.2.2, ZMod.natCast_zmod_val]⟩
  have hno4 := (Bool.and_eq_true _ _ ▸ hno46).1
  have hno6 := (Bool.and_eq_true _ _ ▸ hno46).2
  have h46_chk : ∀ (c₀ : Fin (3 * P)) (w : (tannerGraph H).Walk (.inl c₀) (.inl c₀)),
      w.IsCycle → w.length ≠ 4 ∧ w.length ≠ 6 := by
    intro c₀ w hwc
    have hinl : ∀ {c x}, (tannerGraph H).Adj (.inl c) x → ∃ v, x = .inr v ∧ H c v = 1 :=
      fun {_ x} h ↦ match x with | .inl _ => h.elim | .inr v => ⟨v, rfl, h⟩
    have hinr : ∀ {v x}, (tannerGraph H).Adj (.inr v) x → ∃ c, x = .inl c ∧ H c v = 1 :=
      fun {_ x} h ↦ match x with | .inl c => ⟨c, rfl, h⟩ | .inr _ => h.elim
    refine ⟨fun hlen ↦ ?_, fun hlen ↦ ?_⟩
    · rcases w with _ | ⟨h01, _ | ⟨h12, _ | ⟨h23, _ | ⟨h30, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
        simp [SimpleGraph.Walk.length_cons] at hlen
      have hp := ((SimpleGraph.Walk.cons_isCycle_iff _ h01).mp hwc).1
      simp only [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons,
        SimpleGraph.Walk.support_nil, List.nodup_cons, List.nodup_nil, List.mem_cons,
        List.not_mem_nil, not_or, not_false_eq_true, and_true] at hp
      obtain ⟨v₀, rfl, e01⟩ := hinl h01
      obtain ⟨c₁, rfl, e12⟩ := hinr h12
      obtain ⟨v₁, rfl, e23⟩ := hinl h23
      have hc01 : c₀ ≠ c₁ := fun h ↦ by simp [h] at hp
      have hv01 : v₀ ≠ v₁ := fun h ↦ by simp [h] at hp
      have hi01 : c₀.divNat ≠ c₁.divNat :=
        aff_divNat_ne_of_adj A aF aFInv bF aG aGInv bG hspecZ hinvF hinvG isZ H rfl e01 e12 hc01
      have hk01 : v₀.divNat ≠ v₁.divNat :=
        aff_var_divNat_ne_of_adj A aF aFInv bF aG aGInv bG hspecZ hinvF hinvG isZ H rfl e12 e23
          hv01
      have hst1 :=
        aff_chk_var_chk_step A aF aFInv bF aG aGInv bG hspecZ hinvF hinvG isZ H rfl e01 e12
      have hst2 :=
        aff_chk_var_chk_step A aF aFInv bF aG aGInv bG hspecZ hinvF hinvG isZ H rfl e23 h30
      have hfix := aff_comp_step hst1 hst2
      have hchk := List.all_eq_true.mp (List.all_eq_true.mp hno4 c₀.divNat (List.mem_finRange _))
        c₁.divNat (List.mem_finRange _)
      simp only [hi01, ↓reduceIte] at hchk
      have hchk' := List.all_eq_true.mp (List.all_eq_true.mp hchk v₀.divNat (List.mem_finRange _))
        v₁.divNat (List.mem_finRange _)
      simp only [hk01, ↓reduceIte] at hchk'
      exact no_fixpt_of_affNoFixPt c₀.modNat hchk' hfix
    · rcases w with
        _ | ⟨h01, _ | ⟨h12, _ | ⟨h23, _ | ⟨h34, _ | ⟨h45, _ | ⟨h50, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;>
        simp [SimpleGraph.Walk.length_cons] at hlen
      have hp := ((SimpleGraph.Walk.cons_isCycle_iff _ h01).mp hwc).1
      simp only [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons,
        SimpleGraph.Walk.support_nil, List.nodup_cons, List.nodup_nil, List.mem_cons,
        List.not_mem_nil, not_or, not_false_eq_true, and_true] at hp
      obtain ⟨v₀, rfl, e01⟩ := hinl h01
      obtain ⟨c₁, rfl, e12⟩ := hinr h12
      obtain ⟨v₁, rfl, e23⟩ := hinl h23
      obtain ⟨c₂, rfl, e34⟩ := hinr h34
      obtain ⟨v₂, rfl, e45⟩ := hinl h45
      have hc01 : c₀ ≠ c₁ := fun h ↦ by simp [h] at hp
      have hc12 : c₁ ≠ c₂ := fun h ↦ by simp [h] at hp
      have hc20 : c₂ ≠ c₀ := fun h ↦ by simp [h] at hp
      have hv01 : v₀ ≠ v₁ := fun h ↦ by simp [h] at hp
      have hv12 : v₁ ≠ v₂ := fun h ↦ by simp [h] at hp
      have hv20 : v₂ ≠ v₀ := fun h ↦ by simp [h] at hp
      have hi01 : c₀.divNat ≠ c₁.divNat :=
        aff_divNat_ne_of_adj A aF aFInv bF aG aGInv bG hspecZ hinvF hinvG isZ H rfl e01 e12 hc01
      have hi12 : c₁.divNat ≠ c₂.divNat :=
        aff_divNat_ne_of_adj A aF aFInv bF aG aGInv bG hspecZ hinvF hinvG isZ H rfl e23 e34 hc12
      have hi20 : c₂.divNat ≠ c₀.divNat :=
        aff_divNat_ne_of_adj A aF aFInv bF aG aGInv bG hspecZ hinvF hinvG isZ H rfl e45 h50 hc20
      have hk01 : v₀.divNat ≠ v₁.divNat :=
        aff_var_divNat_ne_of_adj A aF aFInv bF aG aGInv bG hspecZ hinvF hinvG isZ H rfl e12 e23
          hv01
      have hk12 : v₁.divNat ≠ v₂.divNat :=
        aff_var_divNat_ne_of_adj A aF aFInv bF aG aGInv bG hspecZ hinvF hinvG isZ H rfl e34 e45
          hv12
      have hk20 : v₂.divNat ≠ v₀.divNat :=
        aff_var_divNat_ne_of_adj A aF aFInv bF aG aGInv bG hspecZ hinvF hinvG isZ H rfl h50 e01
          hv20
      have hst1 :=
        aff_chk_var_chk_step A aF aFInv bF aG aGInv bG hspecZ hinvF hinvG isZ H rfl e01 e12
      have hst2 :=
        aff_chk_var_chk_step A aF aFInv bF aG aGInv bG hspecZ hinvF hinvG isZ H rfl e23 e34
      have hst3 :=
        aff_chk_var_chk_step A aF aFInv bF aG aGInv bG hspecZ hinvF hinvG isZ H rfl e45 h50
      have hfix := aff_comp_step (aff_comp_step hst1 hst2) hst3
      have hchk1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hno6
        c₀.divNat (List.mem_finRange _)) c₁.divNat (List.mem_finRange _))
        c₂.divNat (List.mem_finRange _)
      simp only [hi01, hi12, hi20] at hchk1
      have hchk2 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk1
        v₀.divNat (List.mem_finRange _)) v₁.divNat (List.mem_finRange _))
        v₂.divNat (List.mem_finRange _)
      simp only [hk01, hk12, hk20] at hchk2
      exact no_fixpt_of_affNoFixPt c₀.modNat hchk2 hfix
  rw [SimpleGraph.le_egirth]
  intro u w hw
  have h3 : 3 ≤ w.length :=
    Nat.cast_le.mp (le_trans (tannerGraph H).three_le_egirth hw.egirth_le_length)
  have heven := (tannerGraph_walk_isLeft_iff_even w).mp rfl
  rcases u with c₀ | v₀
  · have ⟨hne4, hne6⟩ := h46_chk c₀ w hw
    obtain ⟨k, hk⟩ := heven
    exact Nat.cast_le.mpr (by omega : 8 ≤ w.length)
  · have hex : ∃ c₀ : Fin (3 * P), Sum.inl c₀ ∈ w.support := by
      cases w with
      | nil => simp at h3
      | @cons _ y _ hadj _ =>
        rcases y with c₀ | v'
        · exact ⟨c₀, by simp⟩
        · exact hadj.elim
    obtain ⟨c₀, hc₀⟩ := hex
    have ⟨hne4, hne6⟩ := h46_chk c₀ (w.rotate (.inl c₀) hc₀) (hw.rotate hc₀)
    rw [SimpleGraph.Walk.length_rotate] at hne4 hne6
    obtain ⟨k, hk⟩ := heven
    exact Nat.cast_le.mpr (by omega : 8 ≤ w.length)

/-- Tanner graph extended girth and girth equal `8` for the active `X` (`isZ = false`) or `Z`
(`isZ = true`) parity-check matrix of a `(3, 12)` affine APM family when `checkNo46Cycles` passes
and an explicit `8`-cycle is supplied. -/
theorem tannerGraph_egirth_girth_eq_eight_of_aff6 {P : ℕ} [NeZero P] (A : AffineAPMFamily 6 P)
    (aF aFInv bF aG aGInv bG : Fin 6 → ℕ)
    (hspec : ∀ u : Fin 6, (A.aF (u.val : ZMod 6) : ZMod P).val = aF u ∧
      (A.bF (u.val : ZMod 6)).val = bF u ∧ (A.aG (u.val : ZMod 6) : ZMod P).val = aG u ∧
      (A.bG (u.val : ZMod 6)).val = bG u)
    (hinvF : ∀ u : Fin 6, (aF u * aFInv u) % P = 1 % P)
    (hinvG : ∀ u : Fin 6, (aG u * aGInv u) % P = 1 % P)
    (isZ : Bool) (hno46 : checkNo46Cycles P aF aFInv bF aG aGInv bG isZ = true)
    {u₀ : Fin (3 * P) ⊕ Fin (2 * 6 * P)}
    (w₈ : (tannerGraph (if isZ then
      (A.toAPMFamily.toCSSDecomposition 3 (by decide)).HZ
    else (A.toAPMFamily.toCSSDecomposition 3 (by decide)).HX)).Walk u₀ u₀)
    (hw₈ : w₈.IsCycle ∧ w₈.length = 8) :
    let H := if isZ then (A.toAPMFamily.toCSSDecomposition 3 (by decide)).HZ
      else (A.toAPMFamily.toCSSDecomposition 3 (by decide)).HX
    (tannerGraph H).egirth = 8 ∧ (tannerGraph H).girth = 8 := by
  let H := if isZ then (A.toAPMFamily.toCSSDecomposition 3 (by decide)).HZ
    else (A.toAPMFamily.toCSSDecomposition 3 (by decide)).HX
  have hle_eg := tannerGraph_no46_le_egirth A aF aFInv bF aG aGInv bG hspec hinvF hinvG isZ hno46
  have heg : (tannerGraph H).egirth = 8 :=
    le_antisymm (le_trans hw₈.1.egirth_le_length (by rw [hw₈.2]; exact le_rfl)) hle_eg
  refine ⟨heg, le_antisymm
    (by exact_mod_cast heg ▸ (tannerGraph H).natCast_girth_le_egirth) ?_⟩
  obtain ⟨_, w, hw, hgw⟩ := (tannerGraph H).exists_girth_eq_length.mpr fun h ↦ h w₈ hw₈.1
  rw [hgw]
  exact Nat.cast_le.mp (heg ▸ hw.egirth_le_length)

end Papers.arxiv_2604_15307

end
