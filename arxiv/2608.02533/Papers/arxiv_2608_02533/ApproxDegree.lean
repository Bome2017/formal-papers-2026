module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chirag Pabbaraju, "Optimal Unambiguous DNFs
   and Alon-Saks-Seymour", arXiv:2608.02533, https://arxiv.org/abs/2608.02533. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02533.CertVerifier
public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import CslibFrontier.Computability.QueryComplexity.NisanSzegedy
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certificate Complexity vs. Approximate Degree via Cheat-Sheet Verification

Formalization of the Aaronson–Ben-David–Kothari cheat-sheet construction and **Theorem 4**
(`thm:approximate-degree`, `intro.tex:141-144`, `approx-degree.tex:83-149`) of Chirag Pabbaraju,
*Optimal Unambiguous DNFs and Alon-Saks-Seymour* (`arXiv:2608.02533`): a family of total Boolean
functions `G` with unbounded approximate degree `adeg(G)` satisfying
`C(G) ≥ Ω(adeg(G)⁴ / (log (adeg(G) + 2))¹²)`.

## Main definitions

* `cheatSheetCopies`, `cheatSheetCells`, `CheatSheetIdx`: bit-level input layout for the
  cheat-sheet function `G`.
* `cellCheckTree`, `cellValid`: per-cell local decision trees and cell-validity indicators `G_c`.
* `cheatSheetFun`: the total cheat-sheet Boolean function `G` on `BitString (cheatSheetBits n)`.

## Main results

* `cellValid_unique`: at most one cheat-sheet cell `c` can be valid on any input.
* `certificateComplexity_cheatSheetFun_ge`: `C(G) ≥ n * (n - ⌊n/2⌋ + 1) ≥ n² / 2`.
* `sensitivity_cheatSheetFun_ge`: `s(G) ≥ ⌊n/2⌋`, ensuring `adeg(G) = Ω(√n) → ∞`.
* `approxDegree_cheatSheetFun_le`: `adeg(G) ≤ O(√n * (log n)³)`.
* `thm_approximate_degree` (`thm:approximate-degree`): quartic separation
  `C(G) ≥ c * adeg(G)⁴ / (log (adeg(G) + 2))¹²` with unbounded `adeg(G)`.
-/

public section

open Finset Cslib Cslib.QueryComplexity Cslib.BitString

namespace Papers.arxiv_2608_02533

/-! ### Cheat-sheet total function `G` and Theorem 4 (`approx-degree.tex:83-149`) -/

section CheatSheet

/-- Number of copies `r = ⌈log₂(τ + 1)⌉` where `τ = n * (n - ⌊n/2⌋ + 1)`
(`approx-degree.tex:85`). -/
@[expose] def cheatSheetCopies (n : ℕ) : ℕ :=
  Nat.clog 2 (n * (n - n / 2 + 1) + 1)

/-- Number of cheat-sheet cells `L = 2^r`. -/
@[expose] def cheatSheetCells (n : ℕ) : ℕ :=
  2 ^ cheatSheetCopies n

private theorem tau_lt_cheatSheetCells (n : ℕ) :
    n * (n - n / 2 + 1) < cheatSheetCells n := by
  have := Nat.le_pow_clog (by norm_num : 1 < 2) (n * (n - n / 2 + 1) + 1)
  unfold cheatSheetCells cheatSheetCopies
  omega

private theorem cheatSheetCopies_pos {n : ℕ} (hn : 2 ≤ n) : 1 ≤ cheatSheetCopies n := by
  unfold cheatSheetCopies
  have hlt : 1 < n * (n - n / 2 + 1) + 1 := by
    have : 2 ≤ n * (n - n / 2 + 1) := by nlinarith
    omega
  exact Nat.clog_pos (by norm_num) hlt

private theorem cheatSheetCells_le {n : ℕ} (hn : 2 ≤ n) :
    cheatSheetCells n ≤ 2 * (n * n) + 2 := by
  have hrpos : 1 ≤ cheatSheetCopies n := cheatSheetCopies_pos hn
  have h1 : 2 ^ (cheatSheetCopies n - 1) < n * (n - n / 2 + 1) + 1 := by
    by_contra hge
    push Not at hge
    have hle := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hge
    change cheatSheetCopies n ≤ cheatSheetCopies n - 1 at hle
    omega
  have h2 : cheatSheetCells n = 2 * 2 ^ (cheatSheetCopies n - 1) := by
    unfold cheatSheetCells
    cases h : cheatSheetCopies n with
    | zero => omega
    | succ k => simp [pow_succ']
  have h3 : n * (n - n / 2 + 1) ≤ n * n := by
    have : n - n / 2 + 1 ≤ n := by omega
    exact Nat.mul_le_mul_left n this
  omega

/-- Index type of the cheat-sheet function `G`: `r` inputs to `H` (`Sum.inl`) plus `2^r` cells,
each containing `r` certificate descriptions (`Sum.inr`). -/
abbrev CheatSheetIdx (n : ℕ) : Type :=
  (Fin (cheatSheetCopies n) × Fin (2 * (n * n))) ⊕
    (BitString (cheatSheetCopies n) × Fin (cheatSheetCopies n) × CertIdx n)

/-- Total bit length of the cheat-sheet input. -/
def cheatSheetBits (n : ℕ) : ℕ :=
  Fintype.card (CheatSheetIdx n)

/-- Canonical equivalence between `BitString (cheatSheetBits n)` and `CheatSheetIdx n → Bool`. -/
noncomputable def cheatSheetEquiv (n : ℕ) :
    BitString (cheatSheetBits n) ≃ (CheatSheetIdx n → Bool) :=
  Equiv.arrowCongr (Fintype.equivFin (CheatSheetIdx n)).symm (Equiv.refl Bool)

/-- Extract the `a`-th input `z^(a)` to `H` from a cheat-sheet input `Z`. -/
@[expose] def csInputH {n : ℕ} (Z : CheatSheetIdx n → Bool) (a : Fin (cheatSheetCopies n)) :
    BitString (2 * (n * n)) :=
  fun p => Z (Sum.inl (a, p))

/-- Extract the `a`-th certificate description inside cell `c` from a cheat-sheet input `Z`. -/
@[expose] def csCert {n : ℕ} (Z : CheatSheetIdx n → Bool)
    (c : BitString (cheatSheetCopies n)) (a : Fin (cheatSheetCopies n)) : CertIdx n → Bool :=
  fun q => Z (Sum.inr (c, a, q))

/-- Decision tree checking check `(a, ck)` for cell `c` on the cheat-sheet input. -/
noncomputable def cellCheckTree (n : ℕ) (hn : 2 ≤ n) (c : BitString (cheatSheetCopies n))
    (p : Fin (cheatSheetCopies n) × CheckIdx n) : DecisionTree (CheatSheetIdx n) Bool :=
  (verifyCertTree n hn (c p.1) p.2).mapQueries fun q =>
    match q with
    | Sum.inl i => Sum.inl (p.1, i)
    | Sum.inr j => Sum.inr (c, p.1, j)

private theorem cellCheckTree_eval (n : ℕ) (hn : 2 ≤ n) (c : BitString (cheatSheetCopies n))
    (p : Fin (cheatSheetCopies n) × CheckIdx n) (Z : CheatSheetIdx n → Bool) :
    (cellCheckTree n hn c p).eval Z =
      (verifyCertTree n hn (c p.1) p.2).eval (certPairInput (csInputH Z p.1) (csCert Z c p.1)) := by
  rw [cellCheckTree, DecisionTree.eval_mapQueries]
  congr 1
  funext q
  cases q <;> rfl

private theorem cellCheckTree_depth_le (n : ℕ) (hn : 2 ≤ n) (c : BitString (cheatSheetCopies n))
    (p : Fin (cheatSheetCopies n) × CheckIdx n) :
    (cellCheckTree n hn c p).depth ≤ 5 * certBitWidth n + 2 := by
  rw [cellCheckTree, DecisionTree.depth_mapQueries]
  exact verifyCertTree_depth_le n hn (c p.1) p.2

/-- Cell-validity indicator `G_c(Z)` (`approx-degree.tex:90, 112`). -/
noncomputable def cellValid (n : ℕ) (hn : 2 ≤ n) (c : BitString (cheatSheetCopies n))
    (Z : CheatSheetIdx n → Bool) : Bool :=
  decide (∀ p : Fin (cheatSheetCopies n) × CheckIdx n, (cellCheckTree n hn c p).eval Z = true)

/-- The cheat-sheet total Boolean function on `CheatSheetIdx n → Bool`. -/
noncomputable def cheatSheetFunRaw (n : ℕ) (hn : 2 ≤ n) (Z : CheatSheetIdx n → Bool) : Bool :=
  decide (∃ c : BitString (cheatSheetCopies n), cellValid n hn c Z = true)

/-- The cheat-sheet total Boolean function `G : BitString (cheatSheetBits n) → Bool`. -/
noncomputable def cheatSheetFun (n : ℕ) (hn : 2 ≤ n) : BooleanFunction (cheatSheetBits n) :=
  fun x => cheatSheetFunRaw n hn (cheatSheetEquiv n x)

/-- **Unambiguity of cheat-sheet cells (`approx-degree.tex:94`)**: at most one cell `c` can be
valid on any input `Z`. -/
theorem cellValid_unique {n : ℕ} (hn : 2 ≤ n) {Z : CheatSheetIdx n → Bool}
    {c₁ c₂ : BitString (cheatSheetCopies n)}
    (h1 : cellValid n hn c₁ Z = true) (h2 : cellValid n hn c₂ Z = true) : c₁ = c₂ := by
  funext a
  have hv1 := of_decide_eq_true h1
  have hv2 := of_decide_eq_true h2
  have hs1 : pabbarajuPartialFun n hn (csInputH Z a) = some (c₁ a) :=
    verifyCert_sound hn fun ck => by simpa [cellCheckTree_eval] using hv1 (a, ck)
  have hs2 : pabbarajuPartialFun n hn (csInputH Z a) = some (c₂ a) :=
    verifyCert_sound hn fun ck => by simpa [cellCheckTree_eval] using hv2 (a, ck)
  rw [hs1] at hs2
  exact Option.some.inj hs2

/-- **Certificate complexity lower bound for `G` (`approx-degree.tex:96-109`)**:
`C(G) ≥ C₀(G, 0) ≥ n * (n - ⌊n/2⌋ + 1)`. -/
theorem certificateComplexity_cheatSheetFun_ge {n : ℕ} (hn : 2 ≤ n) :
    n * (n - n / 2 + 1) ≤ certificateComplexity (cheatSheetFun n hn) := by
  classical
  let Z₀ : BitString (cheatSheetBits n) := fun _ => false
  have hraw0 : cheatSheetEquiv n Z₀ = fun _ => false := rfl
  have hG0 : cheatSheetFun n hn Z₀ = false := by
    rw [cheatSheetFun, hraw0, cheatSheetFunRaw, decide_eq_false_iff_not]
    rintro ⟨c, hc⟩
    have hv := of_decide_eq_true hc
    have ha0 : Fin (cheatSheetCopies n) := ⟨0, cheatSheetCopies_pos hn⟩
    have hs := verifyCert_sound hn (c := c ha0) (z := csInputH (fun _ => false) ha0)
      (K := csCert (fun _ => false) c ha0)
      fun ck => by simpa [cellCheckTree_eval] using hv (ha0, ck)
    have hnone := pabbarajuPartialFun_zero hn
    change pabbarajuPartialFun n hn (fun _ => false) = some (c ha0) at hs
    rw [hnone] at hs
    cases hs
  refine le_trans ?_ (certificateComplexityAt_le_certificateComplexity (cheatSheetFun n hn) Z₀)
  refine le_certificateComplexityAt fun S hS => ?_
  by_contra hlt
  push Not at hlt
  let e := Fintype.equivFin (CheatSheetIdx n)
  let Sidx : Finset (CheatSheetIdx n) := S.image e.symm
  have hSidx_card : Sidx.card ≤ S.card := Finset.card_image_le
  -- Find a cell `c` untouched by `Sidx` (exists since `2^r > τ > #S`).
  let touchedCells : Finset (BitString (cheatSheetCopies n)) :=
    Finset.univ.filter fun c =>
      ∃ (a : Fin (cheatSheetCopies n)) (q : CertIdx n), Sum.inr (c, a, q) ∈ Sidx
  have htouched_le : touchedCells.card ≤ Sidx.card := by
    let proj : Sidx → Option (BitString (cheatSheetCopies n)) := fun idx =>
      match idx.val with
      | Sum.inl _ => none
      | Sum.inr (c, _, _) => some c
    have hsub : touchedCells.image some ⊆ Finset.univ.image proj := by
      intro o ho
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ho
      obtain ⟨a, q, hmem⟩ := (Finset.mem_filter.mp hc).2
      exact Finset.mem_image.mpr ⟨⟨Sum.inr (c, a, q), hmem⟩, Finset.mem_univ _, rfl⟩
    calc touchedCells.card
        = (touchedCells.image some).card :=
          (Finset.card_image_of_injective _ (Option.some_injective _)).symm
      _ ≤ (Finset.univ.image proj).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset Sidx).card := Finset.card_image_le
      _ = Sidx.card := by simp
  have hcard_cells : Fintype.card (BitString (cheatSheetCopies n)) = cheatSheetCells n := by
    simp [BitString, cheatSheetCells]
  have huntouched : ∃ c : BitString (cheatSheetCopies n), c ∉ touchedCells := by
    by_contra hall
    push Not at hall
    have huniv : touchedCells = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    have hle := htouched_le.trans hSidx_card
    rw [huniv, Finset.card_univ, hcard_cells] at hle
    have htau := tau_lt_cheatSheetCells n
    omega
  obtain ⟨c, hc_not⟩ := huntouched
  -- For each copy `a`, extend the restriction `ρ_a` to `z'_a` with `H(z'_a) = some (c a)`.
  have hext : ∀ a : Fin (cheatSheetCopies n),
      ∃ (za : BitString (2 * (n * n))) (Ka : CertIdx n → Bool),
        (∀ p : Fin (2 * (n * n)), Sum.inl (a, p) ∈ Sidx → za p = false) ∧
        (∀ ck : CheckIdx n, (verifyCertTree n hn (c a) ck).eval (certPairInput za Ka) = true) := by
    intro a
    let Sa : Finset (Fin (2 * (n * n))) := Finset.univ.filter fun p => Sum.inl (a, p) ∈ Sidx
    have hSa_lt : Sa.card < n * (n - n / 2 + 1) := by
      have hinj : Function.Injective (fun p : Fin (2 * (n * n)) =>
          (Sum.inl (a, p) : CheatSheetIdx n)) :=
        fun _ _ h => by injection h with h'; exact (Prod.mk.inj h').2
      have hle : Sa.card ≤ Sidx.card := by
        rw [← Finset.card_image_of_injective Sa hinj]
        refine Finset.card_le_card fun x hx => ?_
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp hp).2
      omega
    let ρa : QueryComplexity.PartialAssignment (2 * (n * n)) := restrict (fun _ => false) Sa
    have hA : Agrees ρa (fun _ => false) := agrees_restrict_iff.mpr fun _ _ => rfl
    have hsz : size ρa < n * (n - n / 2 + 1) := by
      simpa [size, ρa, support_restrict] using hSa_lt
    have hex_z : ∃ za : BitString (2 * (n * n)), Agrees ρa za ∧
        pabbarajuPartialFun n hn za = some (c a) := by
      by_contra hno
      push Not at hno
      have hF : PartialForcesNot (pabbarajuPartialFun n hn) ρa (c a) := hno
      cases hca : c a
      · rw [hca] at hF
        have h1 := notZeroCertComplexityAt_le hA hF
        have h2 := notZeroCertComplexityAt_pabbarajuPartialFun_ge hn
        omega
      · rw [hca] at hF
        have h1 := notOneCertComplexityAt_le hA hF
        have h2 := notOneCertComplexityAt_pabbarajuPartialFun_ge hn
        omega
    obtain ⟨za, hAza, hHza⟩ := hex_z
    obtain ⟨Ka, hKa⟩ := verifyCert_complete hn hHza
    refine ⟨za, Ka, fun p hp => ?_, hKa⟩
    exact agrees_restrict_iff.mp hAza p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩)
  let Z1raw : CheatSheetIdx n → Bool := fun
    | Sum.inl (a, p) => (hext a).choose p
    | Sum.inr (d, a, q) => if d = c then (hext a).choose_spec.choose q else false
  let Z1 : BitString (cheatSheetBits n) := (cheatSheetEquiv n).symm Z1raw
  have hZ1_agree : ∀ p ∈ S, Z1 p = Z₀ p := by
    intro p hp
    have hmem : e.symm p ∈ Sidx := Finset.mem_image.mpr ⟨p, hp, rfl⟩
    have hval : Z1 p = Z1raw (e.symm p) := rfl
    rw [hval]
    cases hidx : e.symm p with
    | inl ap =>
      rw [hidx] at hmem
      exact (hext ap.1).choose_spec.choose_spec.1 ap.2 hmem
    | inr daq =>
      rcases daq with ⟨d, a, q⟩
      rw [hidx] at hmem
      have hne : d ≠ c := by
        rintro rfl
        exact hc_not (Finset.mem_filter.mpr ⟨Finset.mem_univ d, a, q, hmem⟩)
      simp [Z1raw, hne, Z₀]
  have hZ1_true : cheatSheetFun n hn Z1 = true := by
    rw [cheatSheetFun, Equiv.apply_symm_apply, cheatSheetFunRaw, decide_eq_true_eq]
    refine ⟨c, decide_eq_true fun ⟨a, ck⟩ => ?_⟩
    rw [cellCheckTree_eval]
    have h1 : csInputH Z1raw a = (hext a).choose := rfl
    have h2 : csCert Z1raw c a = (hext a).choose_spec.choose := by
      funext q; simp [csCert, Z1raw]
    rw [h1, h2]
    exact (hext a).choose_spec.choose_spec.2 ck
  have hZ1_false : cheatSheetFun n hn Z1 = false := (hS Z1 hZ1_agree).trans hG0
  rw [hZ1_true] at hZ1_false
  cases hZ1_false

/-- **Sensitivity lower bound for `G`**: `s(G) ≥ ⌊n/2⌋`, ensuring `adeg(G) ≥ Ω(√n) → ∞`. -/
theorem sensitivity_cheatSheetFun_ge {n : ℕ} (hn : 2 ≤ n) :
    n / 2 ≤ BitString.sensitivity (cheatSheetFun n hn) := by
  classical
  let i₀ : Fin n := ⟨0, by omega⟩
  have hk_le : n / 2 ≤ (Finset.univ : Finset (Fin n)).card := by simp; omega
  obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq hk_le
  let z1 : BitString (2 * (n * n)) :=
    partialJoin (fun u => decide (u ∈ pabbarajuPosSet n i₀ S)) (fun _ => false)
  have hz1_val : pabbarajuPartialFun n hn z1 = some false := by
    rw [pabbarajuPartialFun_of_term hn (i := i₀) (S := S) hScard]
    · simp [z1]
    · intro u hu; simp [z1, hu]
    · intro v hv
      have hnot : v ∉ pabbarajuPosSet n i₀ S :=
        Finset.disjoint_right.mp (disjoint_pabbarajuPosSet_negSet _ i₀ S) hv
      simp [z1, hnot]
  obtain ⟨K1, hK1⟩ := verifyCert_complete hn hz1_val
  let c0 : BitString (cheatSheetCopies n) := fun _ => false
  let Z1raw : CheatSheetIdx n → Bool := fun
    | Sum.inl (_, p) => z1 p
    | Sum.inr (d, _, q) => if d = c0 then K1 q else false
  let Z1 : BitString (cheatSheetBits n) := (cheatSheetEquiv n).symm Z1raw
  have hZ1_true : cheatSheetFun n hn Z1 = true := by
    rw [cheatSheetFun, Equiv.apply_symm_apply, cheatSheetFunRaw, decide_eq_true_eq]
    refine ⟨c0, decide_eq_true fun ⟨a, ck⟩ => ?_⟩
    rw [cellCheckTree_eval]
    have h1 : csInputH Z1raw a = z1 := rfl
    have h2 : csCert Z1raw c0 a = K1 := by funext q; simp [csCert, Z1raw]
    rw [h1, h2]
    exact hK1 ck
  let a₀ : Fin (cheatSheetCopies n) := ⟨0, cheatSheetCopies_pos hn⟩
  let e := Fintype.equivFin (CheatSheetIdx n)
  let sensEmb : Fin (n * n) ↪ Fin (cheatSheetBits n) :=
    ⟨fun u => e (Sum.inl (a₀, finProdFinEquiv ((0 : Fin 2), u))), fun u₁ u₂ h => by
      have h1 := e.injective h
      injection h1 with h2
      exact (Prod.mk.inj (finProdFinEquiv.injective (Prod.mk.inj h2).2)).2⟩
  have hsens : ∀ q ∈ (pabbarajuPosSet n i₀ S).map sensEmb,
      IsSensitiveCoord (cheatSheetFun n hn) Z1 q := by
    intro q hq
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hq
    intro hflip
    rw [hZ1_true] at hflip
    rw [cheatSheetFun, cheatSheetFunRaw, decide_eq_true_eq] at hflip
    obtain ⟨d, hd⟩ := hflip
    have hvd := of_decide_eq_true hd
    have hsound : pabbarajuPartialFun n hn
        (csInputH (cheatSheetEquiv n (Function.update Z1 (sensEmb v) (!Z1 (sensEmb v)))) a₀) =
        some (d a₀) :=
      verifyCert_sound hn fun ck => by simpa [cellCheckTree_eval] using hvd (a₀, ck)
    obtain ⟨j, S', hS'card, hP', _, _⟩ := (pabbarajuPartialFun_eq_some_iff hn).mp hsound
    have hsub : pabbarajuPosSet n j S' ⊆ (pabbarajuPosSet n i₀ S).erase v := by
      intro w hw
      have h1 := hP' w hw
      have heval_w : partialSplitX
          (csInputH (cheatSheetEquiv n (Function.update Z1 (sensEmb v) (!Z1 (sensEmb v)))) a₀) w =
          if w = v then false else decide (w ∈ pabbarajuPosSet n i₀ S) := by
        change Function.update Z1 (sensEmb v) (!Z1 (sensEmb v))
            (e.symm.symm (Sum.inl (a₀, finProdFinEquiv ((0 : Fin 2), w)))) = _
        have hkey : e.symm.symm (Sum.inl (a₀, finProdFinEquiv ((0 : Fin 2), w))) = sensEmb w := rfl
        rw [hkey]
        by_cases hwv : w = v
        · subst hwv
          rw [Function.update_self]
          simp only [↓reduceIte]
          have hzv : Z1 (sensEmb w) = true := by
            have h1 : Z1 (sensEmb w) = partialSplitX z1 w := by
              change Z1raw (e.symm (e (Sum.inl (a₀, finProdFinEquiv ((0 : Fin 2), w))))) =
                partialSplitX z1 w
              simp [Z1raw, partialSplitX_apply]
            rw [h1, partialSplitX_partialJoin]
            exact decide_eq_true hv
          simp [hzv]
        · have hne : sensEmb w ≠ sensEmb v := fun h => hwv (sensEmb.injective h)
          rw [Function.update_of_ne hne]
          simp only [hwv, ↓reduceIte]
          have h1 : Z1 (sensEmb w) = partialSplitX z1 w := by
            change Z1raw (e.symm (e (Sum.inl (a₀, finProdFinEquiv ((0 : Fin 2), w))))) =
              partialSplitX z1 w
            simp [Z1raw, partialSplitX_apply]
          rw [h1, partialSplitX_partialJoin]
      rw [heval_w] at h1
      by_cases hwv : w = v
      · simp [hwv] at h1
      · simp only [hwv, ↓reduceIte, decide_eq_true_eq] at h1
        exact Finset.mem_erase.mpr ⟨hwv, h1⟩
    have hle := Finset.card_le_card hsub
    rw [card_pabbarajuPosSet, Finset.card_erase_of_mem hv, card_pabbarajuPosSet, hS'card,
      hScard] at hle
    omega
  have hle := card_le_sensitivity_of_forall_isSensitiveCoord hsens
  rw [Finset.card_map, card_pabbarajuPosSet, hScard] at hle
  exact hle

/-- **Approximate degree upper bound for `G` (`approx-degree.tex:111-139`)**:
`adeg(G) ≤ (Nat.clog 2 (3 * L) + 1) * (Nat.sqrt (2 * r * (24n + 5)) + 1) * (5 * B + 2)`. -/
theorem approxDegree_cheatSheetFun_le {n : ℕ} (hn : 2 ≤ n) :
    approxDegree (1 / 3) (cheatSheetFun n hn) ≤
      (Nat.clog 2 (3 * cheatSheetCells n) + 1) *
        (Nat.sqrt (2 * (cheatSheetCopies n * (24 * n + 5))) + 1) *
        (5 * certBitWidth n + 2) := by
  classical
  let r := cheatSheetCopies n
  let L := cheatSheetCells n
  let t := Nat.clog 2 (3 * L) + 1
  let M := r * (24 * n + 5)
  let D := 5 * certBitWidth n + 2
  have hcard_idx : Fintype.card (Fin r × CheckIdx n) = M := by
    simp [M, r, card_checkIdx]
  let eCheck : Fin M ≃ (Fin r × CheckIdx n) := (Fintype.equivFinOfCardEq hcard_idx).symm
  let eBit : CheatSheetIdx n ≃ Fin (cheatSheetBits n) := Fintype.equivFin (CheatSheetIdx n)
  have hcomp (x : BitString (cheatSheetBits n)) : x ∘ eBit = cheatSheetEquiv n x := by
    funext i
    rfl
  -- For each cell `c`, build a polynomial `p_c` of degree `≤ t * (√(2M) + 1) * D` approximating
  -- `G_c` to error `(1 / 3)^t ≤ 1 / (3 * L)`.
  have hcell_poly : ∀ c : BitString r,
      ∃ pc ∈ lowDegree ℝ (Fin (cheatSheetBits n)) (t * (Nat.sqrt (2 * M) + 1) * D),
        ∀ x : BitString (cheatSheetBits n),
          |pc x - bitVal ℝ (cellValid n hn c (cheatSheetEquiv n x))| ≤ (1 / 3 : ℝ) ^ t := by
    intro c
    let T : Fin M → DecisionTree (Fin (cheatSheetBits n)) Bool := fun j =>
      (cellCheckTree n hn c (eCheck j)).mapQueries eBit
    have hT_depth : ∀ j : Fin M, (T j).depth ≤ D := fun j => by
      dsimp only [T]
      rw [DecisionTree.depth_mapQueries]
      exact cellCheckTree_depth_le n hn c (eCheck j)
    obtain ⟨pc, hpc_mem, hpc_err⟩ :=
      exists_poly_approx_and_of_decisionTrees (show 1 ≤ t by omega) T hT_depth
    refine ⟨pc, hpc_mem, fun x => ?_⟩
    have hiff : (∀ j : Fin M, (T j).eval x = true) ↔
        ∀ p : Fin r × CheckIdx n, (cellCheckTree n hn c p).eval (cheatSheetEquiv n x) = true := by
      constructor
      · intro h p
        have hp := h (eCheck.symm p)
        dsimp only [T] at hp
        rw [DecisionTree.eval_mapQueries, hcomp, Equiv.apply_symm_apply] at hp
        exact hp
      · intro h j
        dsimp only [T]
        rw [DecisionTree.eval_mapQueries, hcomp]
        exact h (eCheck j)
    have hdec : decide (∀ j : Fin M, (T j).eval x = true) =
        cellValid n hn c (cheatSheetEquiv n x) := by
      simp only [cellValid, decide_eq_decide]
      exact hiff
    rw [← hdec]
    exact hpc_err x
  let pCell (c : BitString r) : BitString (cheatSheetBits n) → ℝ := (hcell_poly c).choose
  have hpCell_mem (c : BitString r) :
      pCell c ∈ lowDegree ℝ (Fin (cheatSheetBits n)) (t * (Nat.sqrt (2 * M) + 1) * D) :=
    (hcell_poly c).choose_spec.1
  have hpCell_err (c : BitString r) (x : BitString (cheatSheetBits n)) :
      |pCell c x - bitVal ℝ (cellValid n hn c (cheatSheetEquiv n x))| ≤ (1 / 3 : ℝ) ^ t :=
    (hcell_poly c).choose_spec.2 x
  have herr_le : (1 / 3 : ℝ) ^ t ≤ 1 / (3 * (L : ℝ)) := by
    have h3L_pos : (0 : ℝ) < 3 * (L : ℝ) := by
      have : 0 < L := by unfold L cheatSheetCells; positivity
      positivity
    have hpow2 : 3 * L ≤ 2 ^ t := by
      have h1 : 3 * L ≤ 2 ^ Nat.clog 2 (3 * L) := Nat.le_pow_clog (by norm_num : 1 < 2) (3 * L)
      have h2 : 2 ^ Nat.clog 2 (3 * L) ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact h1.trans h2
    have hpow3 : (3 * (L : ℝ)) ≤ (3 : ℝ) ^ t := by
      have h23 : (2 : ℝ) ^ t ≤ (3 : ℝ) ^ t := pow_le_pow_left₀ (by norm_num) (by norm_num) t
      exact (by exact_mod_cast hpow2 : (3 * (L : ℝ)) ≤ (2 : ℝ) ^ t).trans h23
    rw [one_div, inv_pow, one_div, inv_le_inv₀ (by positivity) h3L_pos]
    exact hpow3
  let p : BitString (cheatSheetBits n) → ℝ := ∑ c : BitString r, pCell c
  have hp_mem : p ∈ lowDegree ℝ (Fin (cheatSheetBits n)) (t * (Nat.sqrt (2 * M) + 1) * D) :=
    sum_mem_lowDegree Finset.univ fun c _ => hpCell_mem c
  refine approxDegree_le_of_mem_lowDegree hp_mem fun x => ?_
  have hsum_bv : bitVal ℝ (cheatSheetFun n hn x) =
      ∑ c : BitString r, bitVal ℝ (cellValid n hn c (cheatSheetEquiv n x)) := by
    by_cases hex : ∃ c : BitString r, cellValid n hn c (cheatSheetEquiv n x) = true
    · obtain ⟨c₀, hc₀⟩ := hex
      have hG1 : cheatSheetFun n hn x = true := by
        rw [cheatSheetFun, cheatSheetFunRaw, decide_eq_true_eq]
        exact ⟨c₀, hc₀⟩
      rw [hG1, bitVal_true]
      symm
      rw [Finset.sum_eq_single c₀]
      · rw [hc₀, bitVal_true]
      · intro c _ hne
        have hcf : cellValid n hn c (cheatSheetEquiv n x) = false := by
          rw [← Bool.not_eq_true]
          intro hct
          exact hne (cellValid_unique hn hct hc₀)
        rw [hcf, bitVal_false]
      · intro hm; exact absurd (Finset.mem_univ c₀) hm
    · have hG0 : cheatSheetFun n hn x = false := by
        rw [cheatSheetFun, cheatSheetFunRaw, decide_eq_false_iff_not]
        exact hex
      rw [hG0, bitVal_false]
      symm
      refine Finset.sum_eq_zero fun c _ => ?_
      have hcf : cellValid n hn c (cheatSheetEquiv n x) = false := by
        rw [← Bool.not_eq_true]
        intro hct
        exact hex ⟨c, hct⟩
      rw [hcf, bitVal_false]
  have hLpos : (0 : ℝ) < (L : ℝ) := by
    have : 0 < L := by unfold L cheatSheetCells; positivity
    exact_mod_cast this
  have hp_app : p x = ∑ c : BitString r, pCell c x := Finset.sum_apply x Finset.univ pCell
  rw [hp_app, hsum_bv, ← Finset.sum_sub_distrib]
  calc |∑ c : BitString r, (pCell c x - bitVal ℝ (cellValid n hn c (cheatSheetEquiv n x)))|
      ≤ ∑ c : BitString r, |pCell c x - bitVal ℝ (cellValid n hn c (cheatSheetEquiv n x))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c : BitString r, (1 / (3 * (L : ℝ))) :=
        Finset.sum_le_sum fun c _ => (hpCell_err c x).trans herr_le
    _ = (L : ℝ) * (1 / (3 * (L : ℝ))) := by
        rw [Finset.sum_const, Finset.card_univ]
        simp [BitString, L, cheatSheetCells, r]
    _ = 1 / 3 := by field_simp [hLpos.ne']

/-- Helper bound: `Nat.clog 2 m ≤ Real.log m / Real.log 2 + 1` for `m ≥ 1`. -/
private theorem nat_clog_le_real_log {m : ℕ} (hm : 1 ≤ m) :
    (Nat.clog 2 m : ℝ) ≤ Real.log (m : ℝ) / Real.log 2 + 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases Nat.eq_zero_or_pos (Nat.clog 2 m) with h0 | hpos
  · rw [h0, Nat.cast_zero]
    have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
    have : 0 ≤ Real.log (m : ℝ) / Real.log 2 := div_nonneg hlog_nn hlog2.le
    linarith
  · have hlt : 2 ^ (Nat.clog 2 m - 1) < m := by
      by_contra hge
      push Not at hge
      have hle := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hge
      omega
    have h1 : (2 : ℝ) ^ (Nat.clog 2 m - 1) ≤ (m : ℝ) := by exact_mod_cast hlt.le
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 : ((Nat.clog 2 m - 1 : ℕ) : ℝ) ≤ Real.log (m : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2]; linarith
    have hsub : ((Nat.clog 2 m - 1 : ℕ) : ℝ) = (Nat.clog 2 m : ℝ) - 1 := by
      rw [Nat.cast_sub hpos, Nat.cast_one]
    linarith

/-- **Theorem 4 (`thm:approximate-degree`, `intro.tex:141-144`, `approx-degree.tex:1-149`)**:
There exists an explicit constant `c > 0` and a family of total Boolean functions `f` with
arbitrarily large `1/3`-approximate degree `adeg(f)` satisfying
`C(f) ≥ c * adeg(f)⁴ / (log (adeg(f) + 2))¹²`. -/
theorem thm_approximate_degree :
    ∃ c : ℝ, 0 < c ∧
      ∀ D₀ : ℕ, ∃ (m : ℕ) (f : BooleanFunction m),
        D₀ ≤ approxDegree (1 / 3) f ∧
        c * ((approxDegree (1 / 3) f : ℝ) ^ 4 /
          (Real.log ((approxDegree (1 / 3) f : ℝ) + 2)) ^ 12) ≤
          (certificateComplexity f : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (x := (2 : ℝ)) (by norm_num)
    norm_num at this ⊢; linarith
  -- Choose an explicit positive constant `c > 0`.
  let Kconst : ℝ := 14 * 19 * 30
  let c : ℝ := 1 / (2 * (Kconst * 64) ^ 4)
  refine ⟨c, by positivity, fun D₀ => ?_⟩
  let n : ℕ := max 16 (12 * D₀ ^ 2 + 12)
  have hn16 : 16 ≤ n := le_max_left _ _
  have hn2 : 2 ≤ n := by omega
  let G := cheatSheetFun n hn2
  set d : ℕ := approxDegree (1 / 3) G
  -- Lower bound on `d`: `n / 2 ≤ s(G) ≤ bs(G) ≤ 6 * d²`, hence `n ≤ 12 * d² + 1`.
  have hnsens : n / 2 ≤ 6 * d ^ 2 :=
    (sensitivity_cheatSheetFun_ge hn2).trans
      ((sensitivity_le_blockSensitivity G).trans (blockSensitivity_le_six_mul_approxDegree_sq G))
  have hd_ge_D0 : D₀ ≤ d := by
    have hD2 : 6 * D₀ ^ 2 ≤ n / 2 := by omega
    have hsq : D₀ ^ 2 ≤ d ^ 2 := by omega
    nlinarith
  refine ⟨cheatSheetBits n, G, hd_ge_D0, ?_⟩
  have hd_ge2 : 2 ≤ d := by
    have : 8 ≤ 6 * d ^ 2 := by omega
    nlinarith
  have hn_le_d4 : (n : ℝ) ≤ ((d : ℝ) + 2) ^ 4 := by
    have h1 : n ≤ 12 * d ^ 2 + 1 := by omega
    have h2 : (n : ℝ) ≤ 12 * (d : ℝ) ^ 2 + 1 := by exact_mod_cast h1
    have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge2
    nlinarith
  have hlog_n_ge : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have h4 : (2 : ℝ) ^ 2 ≤ (n : ℝ) := by
      have hn_r : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
      linarith
    have h := Real.log_le_log (by norm_num) h4
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have hlog_d_pos : (0 : ℝ) < Real.log ((d : ℝ) + 2) := by
    have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge2
    exact Real.log_pos (by linarith)
  have hlog_n_le : Real.log (n : ℝ) ≤ 4 * Real.log ((d : ℝ) + 2) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h := Real.log_le_log hn_pos hn_le_d4
    rwa [Real.log_pow] at h
  -- Upper bound each factor of `approxDegree_cheatSheetFun_le`.
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL_le : (3 * cheatSheetCells n : ℝ) ≤ (n : ℝ) ^ 3 := by
    have h1 : 3 * cheatSheetCells n ≤ 6 * (n * n) + 6 := by
      have := cheatSheetCells_le hn2; omega
    have h2 : 6 * (n * n) + 6 ≤ n ^ 3 := by
      have h6 : 6 ≤ n * n := by nlinarith
      calc 6 * (n * n) + 6
          ≤ 7 * (n * n) := by omega
        _ ≤ n * (n * n) := Nat.mul_le_mul_right (n * n) (by omega)
        _ = n ^ 3 := by ring
    exact_mod_cast (h1.trans h2)
  have ht_le : ((Nat.clog 2 (3 * cheatSheetCells n) + 1 : ℕ) : ℝ) ≤ 14 * Real.log (n : ℝ) := by
    have hLpos : 1 ≤ 3 * cheatSheetCells n := by
      have : 0 < cheatSheetCells n := by unfold cheatSheetCells; positivity
      omega
    have h1 := nat_clog_le_real_log hLpos
    have h2 : Real.log ((3 * cheatSheetCells n : ℕ) : ℝ) ≤ 3 * Real.log (n : ℝ) := by
      have hpos : (0 : ℝ) < ((3 * cheatSheetCells n : ℕ) : ℝ) := by exact_mod_cast hLpos
      have h := Real.log_le_log hpos (by simpa using hL_le)
      rwa [Real.log_pow] at h
    have hdiv :
        Real.log ((3 * cheatSheetCells n : ℕ) : ℝ) / Real.log 2 ≤ 6 * Real.log (n : ℝ) := by
      rw [div_le_iff₀ hlog2_pos]
      nlinarith
    push_cast
    linarith
  have hr_le : (cheatSheetCopies n : ℝ) ≤ 6 * Real.log (n : ℝ) := by
    have htau_pos : 1 ≤ n * (n - n / 2 + 1) + 1 := by omega
    have h1 := nat_clog_le_real_log htau_pos
    have htau_le : ((n * (n - n / 2 + 1) + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 + 1 := by
      have : n * (n - n / 2 + 1) ≤ n * n := by
        have : n - n / 2 + 1 ≤ n := by omega
        exact Nat.mul_le_mul_left n this
      have h2 : n * (n - n / 2 + 1) + 1 ≤ n ^ 2 + 1 := by rw [sq]; omega
      exact_mod_cast h2
    have htau_le2 : ((n * (n - n / 2 + 1) + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 * 2 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      linarith
    have hlog_tau :
        Real.log ((n * (n - n / 2 + 1) + 1 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) + Real.log 2 := by
      have hpos : (0 : ℝ) < ((n * (n - n / 2 + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast htau_pos
      have h := Real.log_le_log hpos htau_le2
      rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow] at h
      push_cast at h ⊢
      linarith
    have hdiv :
        Real.log ((n * (n - n / 2 + 1) + 1 : ℕ) : ℝ) / Real.log 2 ≤ 4 * Real.log (n : ℝ) + 1 := by
      rw [div_le_iff₀ hlog2_pos]
      nlinarith
    unfold cheatSheetCopies
    linarith
  have hB_le : ((5 * certBitWidth n + 2 : ℕ) : ℝ) ≤ 30 * Real.log (n : ℝ) := by
    have h1 := nat_clog_le_real_log (m := n + 2) (by omega)
    have hn2_le : ((n + 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : n + 2 ≤ n ^ 2 := by rw [sq]; nlinarith
      exact_mod_cast this
    have hlog2n : Real.log ((n + 2 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      have h := Real.log_le_log (by positivity) hn2_le
      rwa [Real.log_pow] at h
    have hdiv : Real.log ((n + 2 : ℕ) : ℝ) / Real.log 2 ≤ 4 * Real.log (n : ℝ) := by
      rw [div_le_iff₀ hlog2_pos]; nlinarith
    rw [certBitWidth_eq_clog]
    push_cast
    linarith
  have hsqrt_le : ((Nat.sqrt (2 * (cheatSheetCopies n * (24 * n + 5))) + 1 : ℕ) : ℝ) ≤
      19 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
    have hnat_sq : ((Nat.sqrt (2 * (cheatSheetCopies n * (24 * n + 5))) : ℕ) : ℝ) ^ 2 ≤
        (2 * (cheatSheetCopies n * (24 * n + 5)) : ℝ) := by
      have h1 : Nat.sqrt (2 * (cheatSheetCopies n * (24 * n + 5))) ^ 2 ≤
          2 * (cheatSheetCopies n * (24 * n + 5)) := by
        rw [sq]; exact Nat.sqrt_le _
      exact_mod_cast h1
    have h24 : (24 * (n : ℝ) + 5) ≤ 25 * (n : ℝ) := by
      have hn_r : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
      linarith
    have hsq_rhs : (2 * (cheatSheetCopies n * (24 * n + 5)) : ℝ) ≤
        (18 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) ^ 2 := by
      have h1 : (2 : ℝ) * ((cheatSheetCopies n : ℝ) * (24 * (n : ℝ) + 5)) ≤
          2 * (6 * Real.log (n : ℝ) * (25 * (n : ℝ))) := by
        have hstep : (cheatSheetCopies n : ℝ) * (24 * (n : ℝ) + 5) ≤
            (6 * Real.log (n : ℝ)) * (25 * (n : ℝ)) :=
          mul_le_mul hr_le h24 (by positivity) (by positivity)
        linarith
      have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      have hlog_sq : Real.log (n : ℝ) ≤ Real.log (n : ℝ) ^ 2 := by nlinarith
      have h300 : 300 * (n : ℝ) * Real.log (n : ℝ) ≤ 324 * (n : ℝ) * Real.log (n : ℝ) ^ 2 := by
        nlinarith
      have hexp : (18 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) ^ 2 =
          324 * (n : ℝ) * Real.log (n : ℝ) ^ 2 := by
        calc (18 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) ^ 2
            = 324 * (Real.sqrt (n : ℝ)) ^ 2 * Real.log (n : ℝ) ^ 2 := by ring
          _ = 324 * (n : ℝ) * Real.log (n : ℝ) ^ 2 := by rw [hsq]
      linarith
    have hsqrt_part : ((Nat.sqrt (2 * (cheatSheetCopies n * (24 * n + 5))) : ℕ) : ℝ) ≤
        18 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
      have hle_sq := hnat_sq.trans hsq_rhs
      have hnn1 : 0 ≤ ((Nat.sqrt (2 * (cheatSheetCopies n * (24 * n + 5))) : ℕ) : ℝ) :=
        Nat.cast_nonneg _
      have hnn2 : 0 ≤ 18 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by positivity
      nlinarith
    have h1_le : (1 : ℝ) ≤ Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
      have hsn : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
      nlinarith
    push_cast
    linarith
  -- Combine the three factor bounds into `d ≤ (Kconst * 64) * √n * (log (d + 2))³`.
  have hd_le_nat := approxDegree_cheatSheetFun_le hn2
  have hd_le_r : (d : ℝ) ≤
      ((Nat.clog 2 (3 * cheatSheetCells n) + 1 : ℕ) : ℝ) *
      ((Nat.sqrt (2 * (cheatSheetCopies n * (24 * n + 5))) + 1 : ℕ) : ℝ) *
      ((5 * certBitWidth n + 2 : ℕ) : ℝ) := by
    exact_mod_cast hd_le_nat
  have hd_le_logn : (d : ℝ) ≤ Kconst * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 3 := by
    have hprod12 :
        ((Nat.clog 2 (3 * cheatSheetCells n) + 1 : ℕ) : ℝ) *
        ((Nat.sqrt (2 * (cheatSheetCopies n * (24 * n + 5))) + 1 : ℕ) : ℝ) ≤
        (14 * Real.log (n : ℝ)) * (19 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) :=
      mul_le_mul ht_le hsqrt_le (by positivity) (by positivity)
    have hprod123 :
        ((Nat.clog 2 (3 * cheatSheetCells n) + 1 : ℕ) : ℝ) *
        ((Nat.sqrt (2 * (cheatSheetCopies n * (24 * n + 5))) + 1 : ℕ) : ℝ) *
        ((5 * certBitWidth n + 2 : ℕ) : ℝ) ≤
        (14 * Real.log (n : ℝ)) * (19 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) *
          (30 * Real.log (n : ℝ)) :=
      mul_le_mul hprod12 hB_le (by positivity) (by positivity)
    calc (d : ℝ)
        ≤ (14 * Real.log (n : ℝ)) * (19 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) *
            (30 * Real.log (n : ℝ)) := hd_le_r.trans hprod123
      _ = Kconst * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 3 := by simp only [Kconst]; ring
  have hlog3_le : Real.log (n : ℝ) ^ 3 ≤ 64 * Real.log ((d : ℝ) + 2) ^ 3 := by
    have h3 : Real.log (n : ℝ) ^ 3 ≤ (4 * Real.log ((d : ℝ) + 2)) ^ 3 :=
      pow_le_pow_left₀ (by linarith) hlog_n_le 3
    linarith [show (4 * Real.log ((d : ℝ) + 2)) ^ 3 = 64 * Real.log ((d : ℝ) + 2) ^ 3 by ring]
  have hd_le_logd : (d : ℝ) ≤ (Kconst * 64) * Real.sqrt (n : ℝ) * Real.log ((d : ℝ) + 2) ^ 3 := by
    calc (d : ℝ)
        ≤ Kconst * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 3 := hd_le_logn
      _ ≤ Kconst * Real.sqrt (n : ℝ) * (64 * Real.log ((d : ℝ) + 2) ^ 3) :=
          mul_le_mul_of_nonneg_left hlog3_le (by positivity)
      _ = (Kconst * 64) * Real.sqrt (n : ℝ) * Real.log ((d : ℝ) + 2) ^ 3 := by ring
  have hdiv_le : (d : ℝ) / Real.log ((d : ℝ) + 2) ^ 3 ≤ (Kconst * 64) * Real.sqrt (n : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    exact hd_le_logd
  have hpow4 : ((d : ℝ) / Real.log ((d : ℝ) + 2) ^ 3) ^ 4 ≤
      ((Kconst * 64) * Real.sqrt (n : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hdiv_le 4
  have hlhs_eq : ((d : ℝ) / Real.log ((d : ℝ) + 2) ^ 3) ^ 4 =
      (d : ℝ) ^ 4 / Real.log ((d : ℝ) + 2) ^ 12 := by
    rw [div_pow, ← pow_mul]
  have hrhs_eq : ((Kconst * 64) * Real.sqrt (n : ℝ)) ^ 4 = (Kconst * 64) ^ 4 * (n : ℝ) ^ 2 := by
    have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    calc ((Kconst * 64) * Real.sqrt (n : ℝ)) ^ 4
        = (Kconst * 64) ^ 4 * (Real.sqrt (n : ℝ) ^ 2) ^ 2 := by ring
      _ = (Kconst * 64) ^ 4 * (n : ℝ) ^ 2 := by rw [hsq]
  rw [hlhs_eq, hrhs_eq] at hpow4
  have hC_ge : (n : ℝ) ^ 2 ≤ 2 * (certificateComplexity G : ℝ) := by
    have hCnat := certificateComplexity_cheatSheetFun_ge hn2
    have hnsq : n ^ 2 ≤ 2 * (n * (n - n / 2 + 1)) := by
      have h1 : n ≤ 2 * (n - n / 2 + 1) := by omega
      calc n ^ 2 = n * n := sq n
        _ ≤ n * (2 * (n - n / 2 + 1)) := Nat.mul_le_mul_left n h1
        _ = 2 * (n * (n - n / 2 + 1)) := by ring
    exact_mod_cast hnsq.trans (Nat.mul_le_mul_left 2 hCnat)
  have hbound : (d : ℝ) ^ 4 / Real.log ((d : ℝ) + 2) ^ 12 ≤
      (2 * (Kconst * 64) ^ 4) * (certificateComplexity G : ℝ) := by
    calc (d : ℝ) ^ 4 / Real.log ((d : ℝ) + 2) ^ 12
        ≤ (Kconst * 64) ^ 4 * (n : ℝ) ^ 2 := hpow4
      _ ≤ (Kconst * 64) ^ 4 * (2 * (certificateComplexity G : ℝ)) :=
          mul_le_mul_of_nonneg_left hC_ge (by positivity)
      _ = (2 * (Kconst * 64) ^ 4) * (certificateComplexity G : ℝ) := by ring
  calc c * ((d : ℝ) ^ 4 / Real.log ((d : ℝ) + 2) ^ 12)
      ≤ c * ((2 * (Kconst * 64) ^ 4) * (certificateComplexity G : ℝ)) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = (certificateComplexity G : ℝ) := by
        dsimp only [c, Kconst]
        ring

end CheatSheet

end Papers.arxiv_2608_02533
